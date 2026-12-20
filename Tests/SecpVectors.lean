import Verifier

open Verifier

private def runCase : List String → Option (Except Secp.Error Unit)
  | ["point", key] => (hexDecode key).map Secp.checkPoint
  | ["signature", signature] => (hexDecode signature).map Secp.checkSignature
  | [kind, key, signature, input] => do
    let key ← hexDecode key
    let signature ← hexDecode signature
    let input ← hexDecode input
    let digest ← match kind with
      | "digest" => some input
      | "message" => some (sha256 input)
      | _ => none
    return Secp.verify key signature digest
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match runCase (line.dropEnd 1 |>.toString |>.splitOn "\t") with
    | some (.ok ()) => stdout.putStrLn "ok"
    | some (.error status) => stdout.putStrLn (toString status)
    | none => throw (IO.userError "malformed secp vector request")
