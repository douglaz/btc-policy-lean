import Verifier

open Verifier

def main : List String → IO UInt32
  | ["request", vault, request] => do
    match ← validate ⟨vault⟩ ⟨request⟩ with
    | .error refusal =>
      IO.println refusal.code
    | .ok result =>
      IO.println (String.intercalate "," (result.digests.toList.map hexEncode))
      IO.print result.display
    return 0
  | ["descriptors"] => do
    -- One line for each descriptor, branch and index, because there are hundreds of them.
    let mut line := (← (← IO.getStdin).getLine).trimAsciiEnd.toString
    while !line.isEmpty do
      let [text, branch, index] := line.splitOn "\t" | return 2
      let (some branch, some index) := (branch.toNat?, index.toNat?) | return 2
      match DescriptorGrammar.parse text with
      | .error _ => IO.println "unsupported"
      | .ok parsed =>
        let some path := (DestinationScript.expand parsed.output)[branch]? | return 2
        match path.derive index with
        | .ok script => IO.println ((script.map hexEncode).getD "not-derivable")
        | .error reason => IO.eprintln (reprStr reason); return 2
      line := (← (← IO.getStdin).getLine).trimAsciiEnd.toString
    return 0
  | ["checksum", text] => do
    IO.println (verifyDescriptorChecksum text)
    return 0
  | ["sighash", tx, script, amount] => do
    let some tx := hexDecode tx | return 2
    let some script := hexDecode script | return 2
    let some amount := amount.toNat? | return 2
    let .ok tx := Transaction.parseUnsigned tx | return 2
    let some input := tx.inputs[0]? | return 2
    IO.println (hexEncode ((Sighash.prepare tx).digest input script amount))
    return 0
  | ["payee", network, script] => do
    let some script := hexDecode script | return 2
    IO.println (renderPayee network script)
    return 0
  | _ => pure 2
