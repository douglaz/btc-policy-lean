import Verifier

def main (args : List String) : IO UInt32 := do
  let root :: cases := args | return 2
  for name in cases do
    let directory : System.FilePath := System.FilePath.mk root / name
    let outcome ← Verifier.readArtifacts directory
    let code := match outcome with
      | .ok vault => vault.report
      | .error refusal => refusal.code
    IO.println s!"{name}\t{code}"
  return 0
