import Operator.Common
import Node.BackendJson
import Node.Request
import Verifier.CoreTransaction
import Verifier.Psbt
import Verifier.Validate

/-! PSBT packets as the kit plans, reads and completes them. A packet goes out unsigned and
    comes back with signatures an external signer added, so the user and cold keys stay there. -/

namespace Operator.Psbt

open Verifier

structure Entry where
  type : Nat
  keyData : ByteArray
  value : ByteArray

abbrev Map := Array Entry

structure Packet where
  unsigned : ByteArray
  tx : Transaction
  inputs : Array Map
  outputs : Array Map

/-- A vault coin: its outpoint in wire order, its value, the height that confirmed it and its full
    creating transaction. A backup challenge spends no coin, so it has no such transaction. -/
structure Coin where
  txid : ByteArray
  vout : Nat
  amount : Nat
  height : Nat := 0
  parent : ByteArray := .empty

/-- The packet without its partial signatures. -/
def Packet.bare (packet : Packet) : Packet :=
  { packet with inputs := packet.inputs.map (·.filter (·.type != 2)) }

/-- `OPR-46`: the packet as a guardian takes it, without the full previous transactions and without the
    derivation fields of `OPR-94`, which have type 6 in an input and 2 in an output. -/
def Packet.wire (packet : Packet) : Packet :=
  { packet with
    inputs := packet.inputs.map (·.filter fun entry => entry.type != 0 && entry.type != 6)
    outputs := packet.outputs.map (·.filter (·.type != 2)) }

/-- `OPR-94`: the definite keys that sign a file, each with the value of its derivation field. -/
abbrev Signers := List (ByteArray × ByteArray)

def reversed (bytes : ByteArray) : ByteArray := ⟨bytes.data.reverse⟩

def Coin.name (coin : Coin) : String := s!"{hexEncode (reversed coin.txid)}:{coin.vout}"

private def magic : ByteArray := ⟨#[0x70, 0x73, 0x62, 0x74, 0xff]⟩

private def readMap : Binary.Parser Map := do
  let mut entries := #[]
  repeat
    let width ← Binary.compactSize
    if width == 0 then break
    let key ← Binary.take width
    let value ← Binary.varBytes
    match Binary.compactSize.run { bytes := key } with
    | .ok (type, cursor) => entries := entries.push ⟨type, key.extract cursor.pos key.size, value⟩
    | .error _ => Binary.fail
  return entries

/-- `OPR-24`: no command takes a global extended public key, a finalized input or a malformed derivation field. -/
def Packet.decode (bytes : ByteArray) : Except String Packet := do
  let malformed := "is not a PSBT with one unsigned transaction"
  unless bytes.extract 0 5 == magic do throw malformed
  let parser : Binary.Parser (Map × Packet) := do
    let global ← readMap
    let some unsigned := (global.find? (·.type == 0)).map (·.value) | Binary.fail
    let .ok tx := Transaction.parseUnsigned unsigned | Binary.fail
    unless tx.inputs.all (·.scriptSig.isEmpty) do Binary.fail
    let mut inputs := #[]
    for _ in [:tx.inputs.size] do inputs := inputs.push (← readMap)
    let mut outputs := #[]
    for _ in [:tx.outputs.size] do outputs := outputs.push (← readMap)
    unless (← Binary.remaining) == 0 do Binary.fail
    return (global, ⟨unsigned, tx, inputs, outputs⟩)
  let .ok ((global, packet), _) := parser.run { bytes, pos := 5 } | throw malformed
  if global.any (·.type == 1) then throw "carries a global extended public key, which no command here takes"
  if packet.inputs.any (·.any fun entry => entry.type == 7 || entry.type == 8) then
    throw "has a finalized input: have the signer return the partial signature alone"
  let derived := fun (type : Nat) (map : Map) => map.all fun entry =>
    entry.type != type || Psbt.wellFormedDerivation entry.keyData entry.value
  unless packet.inputs.all (derived 6) && packet.outputs.all (derived 2) do throw "has a malformed derivation field"
  return packet

private def writeMap (map : Map) : ByteArray :=
  (map.foldl (fun out entry =>
    let key := Encoding.compactSize entry.type ++ entry.keyData
    out ++ Encoding.compactSize key.size ++ key ++ Encoding.compactSize entry.value.size ++ entry.value)
    .empty).push 0

def Packet.encode (packet : Packet) : ByteArray :=
  (packet.inputs ++ packet.outputs).foldl (· ++ writeMap ·) (magic ++ writeMap #[⟨0, .empty, packet.unsigned⟩])

private def alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def base64 (bytes : ByteArray) : String := Id.run do
  let mut out := ""
  let byte := fun i => (Node.Secret.byteAt bytes i).toNat
  for i in [0:bytes.size:3] do
    let group := byte i * 65536 + byte (i + 1) * 256 + byte (i + 2)
    let rest := bytes.size - i
    out := out.push (alphabet.getD (group / 262144) '=') |>.push (alphabet.getD (group / 4096 % 64) '=')
    out := out.push (if rest > 1 then alphabet.getD (group / 64 % 64) '=' else '=')
    out := out.push (if rest > 2 then alphabet.getD (group % 64) '=' else '=')
  return out

def Packet.text (packet : Packet) : String := base64 packet.encode

def Packet.ofText (text what : String) : Run Packet := do
  let bytes ← need (Node.Request.decodeBase64 text.toUTF8) s!"{what} is not base64"
  liftExcept ((Packet.decode bytes).mapError (s!"{what} {·}"))

/-- A PSBT file, as one line of base64 or binary (`OPR-73`). -/
def Packet.read (path : String) : Run Packet := do
  let bytes ← attempt (IO.FS.readBinFile path) s!"cannot read {path}"
  if bytes.extract 0 5 == magic then return ← liftExcept ((Packet.decode bytes).mapError (s!"{path} {·}"))
  Packet.ofText (← need (String.fromUTF8? bytes) s!"{path} is not a PSBT").trimAscii.toString path

def Packet.txid (packet : Packet) : String := hexEncode (reversed (doubleSha256 packet.unsigned))

/-- A version-2 transaction over vault coins, every input with one sequence number. -/
def spending (coins : List Coin) (sequence : Nat) (outputs : List (ByteArray × Nat)) : S25.UnsignedTx :=
  { inputs := coins.map fun coin => ⟨⟨CoreTransaction.txidNumber coin.txid, coin.vout⟩, sequence⟩
    outputs := outputs.map fun (script, amount) => ⟨script.data.toList, amount⟩ }

/-- Each input carries its full previous transaction, its witness UTXO, SIGHASH_ALL and the vault's
    witness script (`CHN-22`), and the derivation field of each of the `signers`. With `labels`, so does
    each output to the vault (`OPR-94`). -/
def Packet.build (tx : S25.UnsignedTx) (coins : List Coin) (witness : ByteArray) (signers : Signers := [])
    (labels : Bool := false) : Option Packet := do
  let unsigned := CoreTransaction.unsignedBytes tx
  let parsed ← (Transaction.parseUnsigned unsigned).toOption
  let script := p2wsh witness
  let derivations := fun (type : Nat) => ((signers.map fun (key, value) => ⟨type, key, value⟩).toArray : Map)
  let input := fun (coin : Coin) => ((if coin.parent.isEmpty then #[] else #[⟨0, .empty, coin.parent⟩]) ++ #[
    ⟨1, .empty, Encoding.le 8 coin.amount ++ Encoding.compactSize script.size ++ script⟩,
    ⟨3, .empty, Encoding.le 4 1⟩, ⟨5, .empty, witness⟩] ++ derivations 6 : Map)
  let output := fun (output : TxOutput) => if labels && output.script == script then derivations 2 else #[]
  return ⟨unsigned, parsed, (coins.map input).toArray, parsed.outputs.map output⟩

/-- The coin an input says it spends. -/
def Packet.utxo (packet : Packet) (index : Nat) : Option TxOutput := do
  let #[utxo] := (← packet.inputs[index]?).filter (·.type == 1) | none
  guard utxo.keyData.isEmpty
  (Binary.exact Transaction.output utxo.value).toOption

/-- `CHN-22`: every input's witness UTXO is the output its full previous transaction gives it. -/
def Packet.proven (packet : Packet) : Bool :=
  (packet.tx.inputs.zip packet.inputs).zipIdx.all fun ((input, map), index) =>
    (map.find? (·.type == 0)).any fun parent =>
      (parentOutput input parent.value).any (packet.utxo index == some ·)

/-- An input's amount, witness script and BIP143 SIGHASH_ALL digest. -/
def Packet.signing (packet : Packet) (index : Nat) : Option (Nat × ByteArray × ByteArray) := do
  let input ← packet.tx.inputs[index]?
  let output ← packet.utxo index
  let #[witness] := (← packet.inputs[index]?).filter (·.type == 5) | none
  guard witness.keyData.isEmpty
  guard (output.script == p2wsh witness.value)
  return (output.amount, witness.value, (Sighash.prepare packet.tx).digest input witness.value output.amount)

def Packet.amounts (packet : Packet) : Option (List Nat) :=
  (List.range packet.tx.inputs.size).mapM fun index => (packet.signing index).map (·.1)

/-- The DER signature a key left on an input, without its SIGHASH_ALL byte. -/
def Packet.signature (packet : Packet) (index : Nat) (key : ByteArray) : Option ByteArray := do
  let map ← packet.inputs[index]?
  let entry ← map.find? fun entry => entry.type == 2 && entry.keyData == key
  guard (entry.value.size > 1 && Node.Secret.byteAt entry.value (entry.value.size - 1) == 1)
  return entry.value.extract 0 (entry.value.size - 1)

/-- Whether a key's signature on an input verifies against that input's digest. -/
def Packet.signedBy (packet : Packet) (index : Nat) (key : ByteArray) : BaseIO Bool := do
  let (some der, some (_, _, digest)) := (packet.signature index key, packet.signing index) | return false
  return (← Node.Secret.verifySignature key der digest) matches .valid

/-- Adds one key's SIGHASH_ALL signature to every input. -/
def Packet.sign (packet : Packet) (key : Node.Secret.Key) : Run Packet := do
  let some point ← Node.Secret.publicKey key | throw "the signing key has no public key"
  let mut inputs := #[]
  for (map, index) in packet.inputs.zipIdx do
    let (_, _, digest) ← need (packet.signing index) s!"input {index} lacks its witness UTXO or script"
    let some der ← Node.Secret.signDigest key digest | throw "signing failed"
    inputs := inputs.push ((map.filter fun entry => !(entry.type == 2 && entry.keyData == point)).push
      ⟨2, point, der.push 1⟩)
  return { packet with inputs }

private def stackBytes (stack : List ByteArray) : ByteArray :=
  stack.foldl (fun out item => out ++ Encoding.compactSize item.size ++ item) (Encoding.compactSize stack.length)

/-- The network form of the transaction with one witness stack per input. -/
def Packet.final (packet : Packet) (stacks : List (List ByteArray)) : ByteArray :=
  let raw := packet.unsigned
  raw.extract 0 4 ++ ⟨#[0, 1]⟩ ++ raw.extract 4 (raw.size - 4) ++
    stacks.foldl (· ++ stackBytes ·) .empty ++ raw.extract (raw.size - 4) raw.size

end Operator.Psbt
