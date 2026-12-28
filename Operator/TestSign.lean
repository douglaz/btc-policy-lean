import Operator.Backup

/-! `test-sign`, the built-in signer for test networks (`OPR-30`). It refuses a mainnet vault
    before anything else, validates and displays the whole group before it opens the key, signs
    every PSBT in memory and rewrites the files only after all of them have signed. -/

namespace Operator.TestSign

open Verifier
open Psbt (Packet)

/-- What a group of PSBTs is, as validated from the sealed set alone. -/
private inductive Group where
  /-- A Spend pair or a Refresh, through the offline validator's group check (`OPR-23`). -/
  | hot (display : String)
  /-- Recovery artifacts or backup challenges of this vault (`OPR-73`, `OPR-92`). -/
  | cold (display : String)

/-- A refusal kept as a value, for trying the next reading of a group. -/
private def outcome (action : Run α) : Run (Except String α) := do
  try return .ok (← action) catch reason => return .error reason

/-- One cold member in `OPR-29`'s shape, from the witness amounts the validation read. -/
private def coldLine (vault : Sealed) (label : String) (packet : Packet) : Run String := do
  let amounts ← need packet.amounts "an input lacks its witness UTXO or the vault's witness script"
  let funds : Nat := amounts.foldl (· + ·) 0
  let sent : Nat := packet.tx.outputs.foldl (fun sum output => sum + output.amount) 0
  unless sent ≤ funds do throw "the outputs pay more than the inputs hold"
  let outflow : Nat := packet.tx.outputs.foldl (fun sum output =>
    sum + if output.script == vault.script then 0 else output.amount) 0
  let rows := packet.tx.outputs.toList.zipIdx.map fun (output, i) =>
    s!"  output {i}: {output.amount} sat to {renderPayee vault.vault.network output.script}" ++
      (if output.script == vault.script then " (vault change)" else "")
  return "\n".intercalate
    ([s!"{label}: {funds - sent} sat fee, {outflow} sat leaving the vault, {packet.tx.inputs.size} input(s)"] ++ rows)

/-- `CHN-22`: every input's witness UTXO is the output its full previous transaction gives it. -/
private def proven (packet : Packet) : Bool :=
  (packet.tx.inputs.zip packet.inputs).zipIdx.all fun ((input, map), index) =>
    (map.find? (·.type == 0)).any fun parent =>
      (parentOutput input parent.value).any (packet.utxo index == some ·)

/-- A Recovery of this vault (`OPR-73`), or a backup challenge whose one input spends a coin that
    does not exist (`OPR-92`). A holder still checks the destination and, for a challenge, the
    input against their own chain view: this signer opens no network connection. -/
private def coldMember (vault : Sealed) (path : String) (packet : Packet) : Run String := do
  let tx := CoreTransaction.unpack packet.tx
  unless (tx.inputs.map (·.point)).Nodup && tx.outputs.length == 1 do
    throw s!"{path} needs distinct inputs and exactly one payment"
  unless tx.outputs.all (S25.aboveDust S25.dustRelayFee) do
    throw s!"{path} has an output below its dust threshold"
  if let .ok expected ← outcome (Recovery.composed vault (tx.inputs.map (·.point)) tx.outputs) then
    if expected == tx then
      unless proven packet do throw s!"{path}: an input lacks its full previous transaction, or states another output than it gives"
      return ← coldLine vault s!"{path}: recovery transaction" packet
  let some input := packet.tx.inputs[0]? | throw s!"{path} has no input"
  if let .ok expected ← outcome (Backup.challengeTx vault input.txid tx.locktime) then
    if expected == tx then return ← coldLine vault s!"{path}: backup challenge (its input is no coin)" packet
  throw s!"{path} is neither this vault's Recovery transaction nor its backup challenge"

/-- `OPR-23`, `OPR-29` and `OPR-73`: the group's kind and its display, from the sealed set alone. -/
private def classify (vault : Sealed) (members : List (String × String × Packet)) : Run Group := do
  let texts : List String := members.map (·.2.1)
  let arms : List RequestArm := match texts with
    | [refresh] => [.refresh refresh]
    | [first, second] => [.spend first second, .spend second first]
    | _ => []
  let mut refusal := "a Spend is two PSBTs and a Refresh one"
  for arm in arms do
    match validateRequest vault.vault arm with
    | .ok group => return .hot group.display
    | .error reason => if "a Spend".toList.isPrefixOf refusal.toList then refusal := reason.code
  let cold : Run (List String) := members.mapM fun (path, _, packet) => coldMember vault path packet
  match ← outcome cold with
  | .ok lines =>
    return .cold (s!"vault {hexEncode vault.vault.walletId} authorization (caller hint; the sealed state is authority)\n" ++
      "\n".intercalate lines ++ "\n")
  | .error cold =>
    throw s!"the group is refused before the key is opened: as a Spend or Refresh, {refusal}; as cold artifacts, {cold}"

def run (vault : Sealed) (keyPath : String) (paths : List String) : Run String := do
  -- `OPR-30`: a mainnet vault is refused first, by no setting overridable.
  vault.testNetwork
  if paths.isEmpty then throw "test-sign needs at least one --psbt"
  let members ← paths.mapM fun path => do
    let text := (← readLine path).trimAscii.toString
    return (path, text, ← Packet.ofText text path)
  -- Every input must be the sealed vault's own: an input that is not is a refusal, not a skip.
  for (path, _, packet) in members do
    for index in [:packet.tx.inputs.size] do
      let some (_, witness, _) := packet.signing index
        | throw s!"{path}: input {index} lacks its witness UTXO or the vault's witness script"
      unless witness == vault.witness do throw s!"{path}: input {index} is not this vault's"
  let group ← classify vault members
  -- `OPR-29`: the Operator reads what they are about to authorize before the key file is opened.
  IO.print (match group with | .hot text | .cold text => text)
  (← IO.getStdout).flush
  let key ← loadKey keyPath "the test key"
  let some point ← Node.Secret.publicKey key | throw "the test key has no public key"
  let template := vault.vault.template
  let hex := hexEncode point
  match group with
  | .hot _ =>
    unless template.userKey == hex do
      throw (if template.recoveryKeys.contains hex then "a recovery key signs only a Recovery transaction or a backup challenge"
        else "the key is not this vault's user key")
  | .cold _ =>
    unless template.recoveryKeys.contains hex do
      throw (if template.userKey == hex then "the user key signs only a Spend or a Refresh"
        else "the key is not one of this vault's recovery keys")
  -- Every PSBT signs in memory before the first file is rewritten.
  let signed ← members.mapM fun (path, _, packet) => return (path, ← packet.sign key)
  for (path, packet) in signed do
    writeText path (packet.text ++ "\n")
  return "\n".intercalate (signed.map fun (path, packet) => s!"signed {path} {packet.txid}")

end Operator.TestSign
