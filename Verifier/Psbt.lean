import Std.Data.HashSet
import Verifier.Secp
import Verifier.Transaction

namespace Verifier

def p2wsh (witnessScript : ByteArray) : ByteArray :=
  ByteArray.mk #[0, 32] ++ sha256 witnessScript

namespace Psbt

inductive Error where
  | magic | mapFraming | mapCounts | duplicateKey | keyData | keyType
  | version | missingTransaction | transactionFraming | sighashValue | derivation
  | outputWitnessScript | signedInput
  deriving Repr

def Error.code : Error → String
  | .magic => "psbt-magic"
  | .mapFraming => "map-framing"
  | .mapCounts => "map-counts"
  | .duplicateKey => "duplicate-key"
  | .keyData => "key-data"
  | .keyType => "key-type"
  | .version => "psbt-version"
  | .missingTransaction => "missing-transaction"
  | .transactionFraming => "transaction-framing"
  | .sighashValue => "sighash-value"
  | .derivation => "bip32-derivation"
  | .outputWitnessScript => "output-witness-script"
  | .signedInput => "signed-input"

private structure Entry where
  type : Nat
  keyData : ByteArray
  value : ByteArray

structure InputMap where
  parent : Option ByteArray := none
  witnessUtxo : Option ByteArray := none
  sighash : Option Nat := none
  witnessScript : Option ByteArray := none

structure OutputMap where
  hasDerivation : Bool := false

structure Decoded where
  tx : Transaction
  inputs : Array InputMap
  outputs : Array OutputMap

private def readMap : Binary.Parser (Array Entry) := do
  let mut entries := #[]
  let mut keys : Std.HashSet ByteArray := {}
  repeat
    let width ← Binary.compactSize
    if width == 0 then break
    let key ← Binary.take width
    if keys.contains key then Binary.fail .duplicateKey
    keys := keys.insert key
    let (type, cursor) ← fun state =>
      (Binary.compactSize.run { bytes := key }).map (·, state)
    entries := entries.push ⟨type, key.extract cursor.pos key.size, ← Binary.varBytes⟩
  return entries

private def readMaps (count : Nat) : Binary.Parser (Array (Array Entry)) := do
  unless count ≤ (← Binary.remaining) do Binary.fail .mapCounts
  let mut maps := #[]
  for _ in [:count] do
    if (← Binary.remaining) == 0 then Binary.fail .mapCounts
    maps := maps.push (← readMap)
  return maps

private def frameError : Binary.Error → Error
  | .framing => .mapFraming
  | .duplicateKey => .duplicateKey
  | .mapCounts => .mapCounts

private def singleKey (entry : Entry) : Except Error Unit := do
  unless entry.keyData.isEmpty do throw .keyData

private def unsignedBytes (entries : Array Entry) : Except Error ByteArray := do
  let mut unsigned := none
  for entry in entries do
    match entry.type with
    | 0 =>
      singleKey entry
      unsigned := some entry.value
    | 0xfb =>
      singleKey entry
      unless entry.value.data == #[0, 0, 0, 0] do throw .version
    | _ => throw .keyType
  let some bytes := unsigned | throw .missingTransaction
  return bytes

/-- `SPN-8`: whether a derivation field is well formed. -/
def wellFormedDerivation (key value : ByteArray) : Bool :=
  key.size == 33 && (Secp.checkPoint key).isOk && value.size ≥ 4 && value.size % 4 == 0

private def checkDerivation (entry : Entry) : Except Error Unit := do
  unless wellFormedDerivation entry.keyData entry.value do throw .derivation

private def inputFields (entries : Array Entry) : Except Error InputMap := do
  let mut fields : InputMap := {}
  for entry in entries do
    if entry.type == 6 then
      checkDerivation entry
    else
      unless #[0, 1, 3, 5].contains entry.type do throw .keyType
      singleKey entry
      match entry.type with
      | 0 => fields := { fields with parent := some entry.value }
      | 1 => fields := { fields with witnessUtxo := some entry.value }
      | 3 =>
        let sighash ← (Binary.exact (Binary.uint 4) entry.value).mapError (fun _ => Error.sighashValue)
        fields := { fields with sighash := some sighash }
      | _ => fields := { fields with witnessScript := some entry.value }
  return fields

private def outputFields (output : TxOutput) (entries : Array Entry) : Except Error OutputMap := do
  let mut fields : OutputMap := {}
  for entry in entries do
    match entry.type with
    | 1 =>
      singleKey entry
      unless p2wsh entry.value == output.script do throw .outputWitnessScript
    | 2 =>
      checkDerivation entry
      fields := { fields with hasDerivation := true }
    | _ => throw .keyType
  return fields

private def decodeMaps (tx : Transaction) (cursor : Binary.Cursor) : Except Error Decoded := do
  let (rawInputs, cursor) ← ((readMaps tx.inputs.size).run cursor).mapError frameError
  let (rawOutputs, cursor) ← ((readMaps tx.outputs.size).run cursor).mapError frameError
  if cursor.pos != cursor.bytes.size then
    let _ ← (readMap.run cursor).mapError frameError
    throw .mapCounts
  let inputs ← rawInputs.mapM inputFields
  let outputs ← (tx.outputs.zip rawOutputs).mapM fun (txo, entries) => outputFields txo entries
  return ⟨tx, inputs, outputs⟩

private def decodeWitnessMaps (bytes : ByteArray) (cursor : Binary.Cursor) : Except Error Decoded := do
  let tx ← (Transaction.parseWitnessFraming bytes).mapError (fun _ => Error.transactionFraming)
  decodeMaps tx cursor

def parse (bytes : ByteArray) : Except Error Decoded := do
  unless bytes.extract 0 5 == ByteArray.mk #[0x70, 0x73, 0x62, 0x74, 0xff] do throw .magic
  let (global, cursor) ← (readMap.run { bytes, pos := 5 }).mapError frameError
  let unsigned ← unsignedBytes global
  let decoded ← match Transaction.parseUnsigned unsigned with
    | .error _ => decodeWitnessMaps unsigned cursor
    | .ok tx =>
      -- An empty legacy input set and one output share the witness marker and flag.
      -- Prefer an exact legacy map layout and recognize the witness layout for its refusal.
      match decodeMaps tx cursor with
      | .error reason =>
        if tx.inputs.isEmpty then decodeWitnessMaps unsigned cursor <|> .error reason
        else .error reason
      | .ok decoded => pure decoded
  if decoded.tx.hasWitness then throw .signedInput
  return decoded

end Psbt
end Verifier
