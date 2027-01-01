import Node.Carrier
import Node.TaggedHash
import Node.Wire
import Verifier.CoreTransaction
import Verifier.ParentPresence
import Verifier.Secp
import Verifier.Sighash

namespace Node.Request

open Verifier
open Node.Secret (buffer byteAt put)

/-- Scoped access allows tests to compare the public vectors without retaining
    a coordinator digest on the request or the admission state. -/
def withCoordinatorDigest (walletId : ByteArray) (body : Wire.Body) (use : ByteArray → IO α) : IO α :=
  body.revisionFive.withAuthDigest walletId use

inductive Authentication where
  | valid | invalidHex | invalidDer | invalidSignature
  deriving BEq

private def lowerHex (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

private def decodeHex (bytes : @& ByteArray) : ByteArray := Id.run do
  let mut result := buffer (bytes.size / 2)
  for i in [:bytes.size / 2] do
    let high := (lowerHex (byteAt bytes (2 * i))).getD 0
    let low := (lowerHex (byteAt bytes (2 * i + 1))).getD 0
    result := put result i ((high <<< 4) ||| low)
  return result

def authenticateTagged (walletId key : ByteArray) (body : Wire.Body)
    (makeTag : Bool) : IO (Authentication × Option Nat) := do
  let hex := body.signature
  if hex.size % 2 != 0 || Secret.anyByte hex (fun b => (lowerHex b).isNone) then return (.invalidHex, none)
  if hex.size > 144 then return (.invalidDer, none)
  if walletId.size != 32 then return (.invalidSignature, none)
  Secret.withBytes (decodeHex hex) fun der =>
    withCoordinatorDigest walletId body fun digest => do
      match ← Secret.verifySignature key der digest with
      | .valid => return (.valid, ← if makeTag then some <$> Carrier.signatureTag der else pure none)
      | .invalidDer => return (.invalidDer, none)
      | .invalidSignature => return (.invalidSignature, none)

private def sextet (b : UInt8) : Option UInt8 :=
  if 65 ≤ b && b ≤ 90 then some (b - 65)
  else if 97 ≤ b && b ≤ 122 then some (b - 71)
  else if 48 ≤ b && b ≤ 57 then some (b + 4)
  else if b == 43 then some 62
  else if b == 47 then some 63
  else none

private def base64Size (getByte : Nat → UInt8) (start stop : Nat) : Option Nat := do
  let span := stop - start
  unless span != 0 && span % 4 == 0 do failure
  let pad :=
    if getByte (stop - 1) != 61 then 0
    else if getByte (stop - 2) != 61 then 1 else 2
  for i in [start:stop - pad] do
    unless (sextet (getByte i)).isSome do failure
  let last := (sextet (getByte (stop - pad - 1))).getD 0
  unless (pad != 1 || last &&& 3 == 0) && (pad != 2 || last &&& 15 == 0) do failure
  return span / 4 * 3 - pad

@[inline] private def decodedGroup (getByte : Nat → UInt8) (i : Nat) : UInt8 × UInt8 × UInt8 :=
  let a := (sextet (getByte i)).getD 0
  let b := (sextet (getByte (i + 1))).getD 0
  let c := (sextet (getByte (i + 2))).getD 0
  let d := (sextet (getByte (i + 3))).getD 0
  ((a <<< 2) ||| (b >>> 4), (b <<< 4) ||| (c >>> 2), (c <<< 6) ||| d)

/-- Checks the configured credential directly in the string without allocating a decoded copy. -/
def base64Contains (text : @& String) (byte : UInt8) : Bool := Id.run do
  let getByte := fun i =>
    if h : (⟨i⟩ : String.Pos.Raw) < text.rawEndPos then text.getUTF8Byte ⟨i⟩ h else 0
  let some size := base64Size getByte 0 text.utf8ByteSize | return false
  for i in [:text.utf8ByteSize:4] do
    let (a, b, c) := decodedGroup getByte i
    let offset := i / 4 * 3
    if a == byte || (offset + 1 < size && b == byte) || (offset + 2 < size && c == byte) then
      return true
  return false

def decodeBase64 (text : @& ByteArray) : Option ByteArray := do
  let mut start := 0
  let mut stop := text.size
  while Wire.whitespaceByte (byteAt text start) do start := start + 1
  while start < stop && Wire.whitespaceByte (byteAt text (stop - 1)) do stop := stop - 1
  let size ← base64Size (byteAt text) start stop
  let mut result := buffer size
  let mut offset := 0
  for i in [start:stop:4] do
    let (a, b, c) := decodedGroup (byteAt text) i
    result := put result offset a
    result := put result (offset + 1) b
    result := put result (offset + 2) c
    offset := offset + 3
  return result

structure Keys where
  coordinator : ByteArray
  user : ByteArray
  witnessScript : ByteArray

private def spanBytes (bytes : @& ByteArray) (span : ParentPresence.Span) : ByteArray :=
  bytes.extract span.start span.endPos

private def spanMatches (bytes : @& ByteArray) (span : ParentPresence.Span) (other : @& ByteArray) : Bool := Id.run do
  if span.size != other.size then return false
  for i in [:span.size] do
    if byteAt bytes (span.start + i) != byteAt other i then return false
  return true

private def readValue (bytes : ByteArray) (span : ParentPresence.Span) (parse : Binary.Parser α) :
    Except Binary.Error α := do
  let (value, endCursor) ← parse.run { bytes, pos := span.start }
  if endCursor.pos != span.endPos then throw .framing
  return value

private def witnessOutput (bytes : ByteArray) (span : ParentPresence.Span) :
    Except Binary.Error (Nat × List UInt8) := do
  let (amount, script) ← readValue bytes span do
    let amount ← Binary.uint 8
    let size ← Binary.compactSize
    let start ← Binary.position
    Binary.skip size
    return (amount, { start, size : ParentPresence.Span })
  return (amount, (List.range script.size).map (fun i => byteAt bytes (script.start + i)))

private structure InputFields where
  utxo : Option (Nat × List UInt8) := none
  userSignature : Option ParentPresence.Span := none
  sighash : Option Nat := none

/-- `SPN-8`: an input may state the witness script only as the sealed one, byte for byte, and carries
    no finalized script or witness, not even an empty one. -/
private def inputFields (bytes : ByteArray) (keys : Keys) (entries : Array ParentPresence.Entry) :
    Except Binary.Error InputFields := do
  let mut fields : InputFields := {}
  for entry in entries do
    match entry.kind with
    | 1 =>
      unless entry.keyData.size == 0 do throw .framing
      fields := { fields with utxo := some (← witnessOutput bytes entry.value) }
    | 2 =>
      unless entry.keyData.size == 33 || entry.keyData.size == 65 do throw .framing
      if spanMatches bytes entry.keyData keys.user then
        fields := { fields with userSignature := some entry.value }
    | 3 =>
      unless entry.keyData.size == 0 do throw .framing
      fields := { fields with sighash := some (← readValue bytes entry.value (Binary.uint 4)) }
    | 5 =>
      unless entry.keyData.size == 0 && spanMatches bytes entry.value keys.witnessScript do throw .framing
    | 7 | 8 => throw .framing
    | _ => pure ()
  return fields

private abbrev Buffers := IO.Ref (Array ByteArray)

private def withBuffers (use : Buffers → IO α) : IO α := do
  let buffers ← IO.mkRef #[]
  try use buffers
  finally
    for bytes in ← buffers.get do Secret.wipe bytes

private def ownTransaction (buffers : Buffers) (tx : Transaction) : BaseIO Unit := do
  for input in tx.inputs do
    buffers.modify fun owned => owned.push input.txid |>.push input.scriptSig
  for output in tx.outputs do buffers.modify (·.push output.script)

private def outputHasDerivation (bytes : @& ByteArray) (entries : Array ParentPresence.Entry) :
    IO (Option Bool) := do
  let mut hasDerivation := false
  for entry in entries do
    if entry.kind == 2 then
      unless entry.keyData.size == 33 && entry.value.size ≥ 4 && entry.value.size % 4 == 0 do
        return none
      let valid ← Secret.withBytes (spanBytes bytes entry.keyData) fun key =>
        pure (Secp.checkPoint key).isOk
      unless valid do return none
      hasDerivation := true
  return some hasDerivation

/-- `CHN-34`: the least and the most virtual bytes of a finalized member. A node's signature is 8 to 71 bytes
    of DER and its sighash byte. Only the least one reads the sizes of the user signatures: the most takes the
    longest there too, so that it is the size a composer plans with. -/
def witnessBounds (txSize scriptSize threshold : Nat) (users : List Nat) : Nat × Nat :=
  let prefixLength := fun size => (Verifier.Encoding.compactSize size).size
  let perInput := fun userSize sigSize =>
    prefixLength (threshold + 4) + 1 + threshold * (prefixLength sigSize + sigSize) +
      prefixLength userSize + userSize + 2 + prefixLength scriptSize + scriptSize
  let weight := fun (users : List Nat) size => txSize * 4 + 2 + (users.map (perInput · size)).sum
  ((weight users 9 + 3) / 4, (weight (users.map fun _ => 72) 72 + 3) / 4)

/-- Read public outpoints for backend preflight without interpreting PSBT input
    or output maps. The registration decoder owns the full framing decision. -/
def preflightPoints (encoded : @& ByteArray) : IO (Option (List S25.Outpoint)) := do
  let some bytes := decodeBase64 encoded | return none
  Secret.withBytes bytes fun bytes => do
    let .ok raw := ParentPresence.unsignedSpan bytes | return none
    unless raw.size ≤ 100000 do return none
    let parse : Binary.Parser (List S25.Outpoint) := do
      Binary.skip 4
      let count ← Binary.compactSize
      unless (← Binary.position) + 41 * count ≤ raw.endPos do Binary.fail
      let mut points := []
      for _ in [:count] do
        let id ← Binary.uint 32
        let index ← Binary.uint 4
        unless (← Binary.compactSize) == 0 do Binary.fail
        Binary.skip 4
        points := ⟨id, index⟩ :: points
      return points.reverse
    return (parse.run' ⟨bytes, raw.start⟩).toOption

/-- Read the PSBT's public transaction, claims and witness bytes for the executable core.
    Coordinator authentication fields stay in the owned request buffer. -/
def coreMember (keys : Keys) (threshold federation : Nat) (encoded : @& ByteArray)
    (wireKey : Option ByteArray := none) :
    IO (Option S25.RawMember) := withBuffers fun buffers => do
  let some bytes := decodeBase64 encoded | return none
  buffers.modify (·.push bytes)
  let .ok frame := ParentPresence.inspect bytes (wireKey.map fun _ => 100000) | return none
  let txBytes := spanBytes bytes frame.unsigned
  buffers.modify (·.push txBytes)
  let .ok tx := Transaction.parseUnsigned txBytes | return none
  ownTransaction buffers tx
  unless tx.inputs.all (·.scriptSig.isEmpty) do return none
  let .ok entries := frame.inputs.mapM (inputFields bytes keys) | return none
  let derivations ← frame.outputs.mapM (outputHasDerivation bytes)
  unless derivations.all Option.isSome do return none
  let core := CoreTransaction.unpack tx
  let witnessScript := keys.witnessScript.data.toList
  let facts := (core.inputs.zip entries.toList).map fun (input, entry) =>
    let amount := (entry.utxo.map (·.1)).getD 0
    let script := (entry.utxo.map (·.2)).getD []
    (⟨input.point, amount, script, witnessScript⟩ : S25.InputFact)
  let signatures := entries.toList.map fun entry =>
    if entry.sighash.any (· != 1) then [0]
    else match entry.userSignature with
      | none => []
      | some span => (List.range span.size).map (fun offset => byteAt bytes (span.start + offset))
  let (sizeLower, sizeUpper) := witnessBounds txBytes.size keys.witnessScript.size threshold
    (entries.toList.map fun entry => (entry.userSignature.map (·.size)).getD 0)
  -- Compact length prefixes, key type, compressed key and the largest signature.
  let perSignature := 1 + 1 + 33 + 1 + 73
  let exact := match wireKey with
    | some key => key
    | none => bytes.extract 0 bytes.size
  return some {
    bytes := exact, tx := core, facts
    userSigs := signatures, hasNonWitnessUtxo := frame.parentPresent, sizeLower, sizeUpper
    retainedBytes := bytes.size + core.inputs.length * federation * perSignature
    missingWitness := (entries.toList.zipIdx.filter (fun (entry, _) => entry.utxo.isNone)).map Prod.snd
    changeHints := (derivations.toList.zipIdx.filter (fun (entry, _) => entry == some true)).map Prod.snd
  }

end Node.Request
