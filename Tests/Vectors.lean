import Verifier

open Verifier

private def showBytes (bytes : Option ByteArray) : String :=
  (bytes.map hexEncode).getD "refused"

private def decodeText (input : String) : Option String :=
  hexDecode input >>= String.fromUTF8?

private def keyResult (encoded network : String) : Option String := do
  let expected ← match network with
    | "xpub" => some (some ExtendedKeyFlavor.xpub)
    | "tpub" => some (some ExtendedKeyFlavor.tpub)
    | "any" => some none
    | _ => none
  let key ← decodeExtendedPublicKey encoded expected
  let flavor := match key.flavor with | .xpub => "xpub" | .tpub => "tpub"
  return flavor ++ ":" ++ hexEncode key.key

private def runCase : List String → Option String
  | ["hex", input] => some (showBytes (hexDecode input))
  | ["bytes", input] => do
    let values ← (input.splitOn ",").mapM String.toNat?
    return showBytes (checkedBytes values)
  | ["sha", input] => (hexDecode input).map (hexEncode ∘ sha256)
  | ["sha-a", input] => input.toNat? |>.map fun n => hexEncode (sha256 ⟨Array.replicate n 0x61⟩)
  | ["double", input] => (hexDecode input).map (hexEncode ∘ doubleSha256)
  | ["tagged", tag, input] => (hexDecode input).map (hexEncode ∘ taggedHash tag)
  | ["checksum", input] => do
    let body ← decodeText input
    return (descriptorChecksum body).getD "refused"
  | ["descriptor", input] => (decodeText input).map (toString ∘ verifyDescriptorChecksum)
  | ["base58check", input] => some (showBytes (decodeBase58Check input))
  | ["key", input, network] => some ((keyResult input network).getD "refused")
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let fields := line.dropEnd 1 |>.toString |>.splitOn "\t"
    match runCase fields with
    | some output => stdout.putStrLn output
    | none => throw (IO.userError "malformed vector request")
