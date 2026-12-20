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
  | ["descriptor", text, branch, index] => do
    let some branch := branch.toNat? | return 2
    let some index := index.toNat? | return 2
    let .ok parsed := DescriptorGrammar.parse text | IO.println "unsupported"; return 0
    let some path := (DestinationScript.expand parsed.output)[branch]? | return 2
    match path.derive index with
    | .ok script => IO.println ((script.map hexEncode).getD "not-derivable")
    | .error reason => IO.eprintln (reprStr reason); return 2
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
