import Verifier

namespace Verifier

private def verifySynopsis : String := "Usage: btc-policy-verify verify <artifact-dir>\n"

private def validateSynopsis : String := "Usage: btc-policy-verify validate <artifact-dir> <request-file>\n"

private def synopsis : String := verifySynopsis ++ validateSynopsis

private def validArgs (args : List String) : IO Bool := do
  -- Lean's executable wrapper replaces invalid UTF-8 with U+FFFD.
  if !args.any (·.contains '�') then return true
  let .ok raw ← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO | return false
  let some endOfProgram := raw.data.findIdx? (· == 0) | return false
  let expected := args.foldl (fun bytes arg => (bytes ++ arg.toUTF8).push 0) ByteArray.empty
  return (raw.extract (endOfProgram + 1) raw.size).data == expected.data

private def writeChecked (stream : IO.FS.Stream) (message : String) : IO Bool := do
  let written ← (unless message.isEmpty do stream.putStr message).toBaseIO
  let flushed ← stream.flush.toBaseIO
  return written.isOk && flushed.isOk

private def finish (status : UInt32) (output diagnostic : String) : IO UInt32 := do
  let outOk ← writeChecked (← IO.getStdout) output
  let diagnostic := if outOk then diagnostic else
    "output-write\nCould not write or flush standard output.\n"
  let errOk ← writeChecked (← IO.getStderr) diagnostic
  return if outOk && errOk then status else 1

def runCli (args : List String) : IO UInt32 := do
  let usage := match args.head? with
    | some "verify" => verifySynopsis
    | some "validate" => validateSynopsis
    | some "--help" => verifySynopsis
    | _ => synopsis
  unless ← validArgs args do return ← finish 2 "" usage
  match args with
  | ["verify", "--help"] => finish 0 verifySynopsis ""
  | ["validate", "--help"] => finish 0 validateSynopsis ""
  | ["verify", directory] =>
    if directory.isEmpty || directory.startsWith "-" then return ← finish 2 "" usage
    match ← verifyArtifacts (System.FilePath.mk directory) with
    | .ok vault => finish 0 (vault.report ++ "\n") ""
    | .error refusal =>
      finish 1 "" (refusal.code ++ "\nThe public ceremony artifacts could not be verified.\n")
  | ["validate", directory, requestPath] =>
    if [directory, requestPath].any (fun arg => arg.isEmpty || arg.startsWith "-") then
      return ← finish 2 "" usage
    match ← validate (System.FilePath.mk directory) (System.FilePath.mk requestPath) with
    | .ok group => finish 0 group.display ""
    | .error refusal => finish 1 "" (refusal.code ++ "\n" ++ refusal.explanation ++ "\n")
  | _ => finish 2 "" usage

end Verifier

def main : List String → IO UInt32 := Verifier.runCli
