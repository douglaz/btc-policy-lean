import Verifier

open Verifier

private def parseIndex (text : String) : Option UInt32 := do
  let index ← text.toNat?
  guard (index < 0x100000000)
  return index.toUInt32

private def extendedFields (result : Except ExtendedPublicKey.DerivationError ExtendedPublicKey) :
    Option String := do
  match result with
  | .error error => return toString error
  | .ok child =>
    let encoded ← encodeExtendedPublicKey child
    return String.intercalate ":" [encoded, hexEncode child.key, hexEncode child.chainCode,
      toString child.depth, hexEncode child.parentFingerprint, toString child.childNumber]

private def runCase : List String → Option String
  | ["sha512", input] => (hexDecode input).map (hexEncode ∘ sha512)
  | ["sha512-a", count] => count.toNat? |>.map fun n => hexEncode (sha512 ⟨Array.replicate n 0x61⟩)
  | ["ripemd160", input] => (hexDecode input).map (hexEncode ∘ ripemd160)
  | ["ripemd160-a", count] =>
    count.toNat? |>.map fun n => hexEncode (ripemd160 ⟨Array.replicate n 0x61⟩)
  | ["hash160", input] => (hexDecode input).map (hexEncode ∘ hash160)
  | ["hmac", key, message, length] => do
    let digest := hmacSha512 (← hexDecode key) (← hexDecode message)
    guard (digest.size == 64)
    return hexEncode (digest.extract 0 (← length.toNat?))
  | ["invalid", encoded] =>
    some (if (decodeExtendedPublicKey encoded).any (fun key => (Secp.checkPoint key.key).isOk)
          then "accepted" else "refused")
  | ["child", encoded, index] => do
    let parent ← decodeExtendedPublicKey encoded
    extendedFields (parent.deriveChild (← parseIndex index))
  | ["path", encoded, steps, indices] => do
    let parent ← decodeExtendedPublicKey encoded
    let path ← (steps.splitOn ",").mapM parseIndex
    let indices ← (indices.splitOn ",").mapM parseIndex
    match parent.derivePath path.toArray with
    | .error error => return toString error
    | .ok fixedParent =>
      return String.intercalate ";" (← indices.mapM
        (fun index => extendedFields (fixedParent.deriveChild index)))
  | ["tweak", key, tweak] => do
    match Secp.tweakAdd (← hexDecode key) (← hexDecode tweak) with
    | .ok child => return hexEncode child
    | .error error => return toString error
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let label :: request := line.dropEnd 1 |>.toString |>.splitOn "\t"
      | throw (IO.userError "missing derivation case label")
    let some output := runCase request
      | throw (IO.userError s!"malformed derivation case: {label}")
    stdout.putStrLn s!"{label}\t{output}"
