import Verifier.Bytes
import Verifier.SHA256
import Verifier.Encoding

namespace Verifier

private def base58Alphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

private def decodeBase58 (input : String) : Option ByteArray := do
  let chars := input.toList
  let zeroCount := (chars.takeWhile (· == '1')).length
  let value ← chars.foldlM (fun value c => do
    let digit ← base58Alphabet.idxOf? c
    return value * 58 + digit) 0
  let byteCount := if value == 0 then 0 else value.log2 / 8 + 1
  return ⟨Array.replicate zeroCount 0⟩ ++ Encoding.be byteCount value

def decodeBase58Check (input : String) : Option ByteArray := do
  let bytes ← decodeBase58 input
  guard (bytes.size ≥ 4)
  let checksumStart := bytes.size - 4
  let payload := bytes.extract 0 checksumStart
  guard (bytes.extract checksumStart bytes.size == (doubleSha256 payload).extract 0 4)
  return payload

inductive ExtendedKeyFlavor where
  | xpub
  | tpub
  deriving BEq, DecidableEq, Repr

structure ExtendedPublicKey where
  flavor : ExtendedKeyFlavor
  key : ByteArray
  chainCode : ByteArray
  depth : UInt8
  parentFingerprint : ByteArray
  childNumber : UInt32
  deriving BEq

namespace ExtendedPublicKey

/-- BIP32 `ser_32`. -/
def serializeChildNumber (index : UInt32) : ByteArray :=
  ⟨#[ (index >>> 24).toUInt8, (index >>> 16).toUInt8, (index >>> 8).toUInt8, index.toUInt8 ]⟩

end ExtendedPublicKey

/-- Deserialize the BIP32 public form. The returned key still needs curve point validation. -/
def decodeExtendedPublicKey (input : String) (expected : Option ExtendedKeyFlavor := none) :
    Option ExtendedPublicKey := do
  -- An 82-byte value has at most 112 Base58 digits, including leading zeroes.
  guard (input.utf8ByteSize ≤ 112)
  let payload ← decodeBase58Check input
  let (depth, tag) ← if h : payload.size = 78 then
    some (payload[4]'(by omega), payload[45]'(by omega))
  else none
  let version := Encoding.bigValue (payload.extract 0 4)
  let flavor ← match version with
    | 0x0488b21e => some ExtendedKeyFlavor.xpub
    | 0x043587cf => some ExtendedKeyFlavor.tpub
    | _ => none
  guard (expected.all (· == flavor))
  if depth == 0 then
    guard ((payload.extract 5 13).data.all (· == 0))
  let key := payload.extract 45 78
  guard (tag == 2 || tag == 3)
  let chainCode := payload.extract 13 45
  let parentFingerprint := payload.extract 5 9
  let childNumber := (Encoding.bigValue (payload.extract 9 13)).toUInt32
  return { flavor, key, chainCode, depth, parentFingerprint, childNumber }

private def encodeBase58 (bytes : ByteArray) : String := Id.run do
  let mut value := 0
  let mut zeroes := 0
  for byte in bytes do
    if value == 0 && byte == 0 then zeroes := zeroes + 1
    value := value * 256 + byte.toNat
  let mut digits := []
  -- The byte count bounds the number of Base58 digits by two per byte.
  for _ in [:bytes.size * 2] do
    if value == 0 then break
    digits := (base58Alphabet.drop (value % 58)).headD '1' :: digits
    value := value / 58
  return String.ofList (List.replicate zeroes '1' ++ digits)

/-- Serialize BIP32 public metadata and key bytes, with the same framing checks as the decoder. -/
def encodeExtendedPublicKey (key : ExtendedPublicKey) : Option String := do
  guard (key.key.size == 33 && key.chainCode.size == 32 && key.parentFingerprint.size == 4)
  let tag := key.key.data.getD 0 0
  guard (tag == 2 || tag == 3)
  if key.depth == 0 then
    guard (key.parentFingerprint.data.all (· == 0) && key.childNumber == 0)
  let version : UInt32 := match key.flavor with
    | .xpub => 0x0488b21e
    | .tpub => 0x043587cf
  let payload := (ExtendedPublicKey.serializeChildNumber version).push key.depth ++
    key.parentFingerprint ++ ExtendedPublicKey.serializeChildNumber key.childNumber ++
    key.chainCode ++ key.key
  return encodeBase58 (payload ++ (doubleSha256 payload).extract 0 4)

end Verifier
