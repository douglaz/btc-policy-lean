import Operator.Coordinator
import S25Core.Recovery

/-! Recovery from the cold artifacts: the sealed set, two of the three recovery keys and the
    operator's own Bitcoin Core. No guardian takes part. -/

namespace Operator.Recovery

open Verifier
open Node.BackendJson (field array str bool)
open Psbt (Coin Packet)

/-- BIP68: a time lock of `units` matures when the tip's median time past reaches that of the
    block before the coin's, plus 512 seconds a unit. Both times are the inventory's evidence. -/
private def maturity (vault : Sealed) (accepted : Accepted) (coins : List Row) : List String × Bool := Id.run do
  let now := accepted.time
  let span := (vault.lock - 0x00400000) * 512
  let mut rows := []
  let mut mature := true
  for { coin, since, .. } in coins do
    let due := since + span
    if now < due then mature := false
    rows := rows ++ [s!"coin {coin.name} {coin.amount} sat: spendable at median time past {due}, " ++
      (if now < due then s!"{due - now} s after the tip's {now}" else s!"reached at the tip's {now}")]
  return (rows, mature)

def composed (vault : Sealed) (points : List S25.Outpoint) (outputs : List S25.Output) :
    Run S25.UnsignedTx :=
  need (S25.recoveryTransaction vault.lock points outputs)
    "no Recovery transaction: the descriptor's lock is not a relative time lock, or a side is empty"

/-- The address as the operator's own Core reads it, which also ties it to the network. -/
private def destination (core : Core) (address : String) : Run ByteArray := do
  let reply ← core.call "validateaddress" (Json.quote address)
  unless (← read (field reply "isvalid" >>= bool) "isvalid") do
    throw s!"{address} is not an address of this Bitcoin Core's network"
  read (field reply "scriptPubKey" >>= Node.BackendJson.hex) "scriptPubKey"

def plan (vault : Sealed) (core : Core) (args : Args) (address : String) (fee : Nat)
    (out : String) : Run String := do
  let script ← destination core address
  let (accepted, chosen) ← core.chosen vault args
  let coins := chosen.map (·.coin)
  let funds := coins.foldl (· + ·.amount) 0
  -- `CHN-19`: the one output must reach its own script's dust threshold.
  let floor := S25.dustThreshold script.data.toList
  unless fee + floor ≤ funds do
    throw s!"the coins hold {funds} sat: too little for a {fee} sat fee and a {floor} sat output"
  let tx ← composed vault (coins.map fun coin => ⟨CoreTransaction.txidNumber coin.txid, coin.vout⟩)
    [⟨script.data.toList, funds - fee⟩]
  let packet ← need (Packet.build tx coins vault.witness) "the Recovery transaction does not encode"
  writeText out (packet.text ++ "\n")
  let (rows, _) := maturity vault accepted chosen
  return "\n".intercalate ([s!"recovery {packet.txid} version {tx.version} sequence {vault.lock} on " ++
    s!"{coins.length} input(s), {funds - fee} sat to {address}, fee {fee} sat"] ++ rows ++
    ["unsigned: two of the three recovery keys sign it before recover finalize"])

/-- The first two recovery keys, in descriptor order, whose signatures verify on an input. -/
private def coldPair (vault : Sealed) (packet : Packet) (index : Nat) : Run (List ByteArray) := do
  let mut found := []
  for key in vault.vault.template.recoveryKeys do
    let point ← hexBytes key 33 "recovery key"
    if ← packet.signedBy index point then
      if let some der := packet.signature index point then found := found ++ [der.push 1]
  unless found.length ≥ 2 do
    throw s!"input {index} carries {found.length} valid recovery signature(s); Recovery needs 2"
  return found.take 2

/-- Checks the packet is this vault's Recovery and nothing else, assembles the witness and
    asks Core whether the chain takes it. It is sent only with `--broadcast`. -/
def finalize (vault : Sealed) (core : Core) (path : String) (out : Option String) (broadcast : Bool) :
    Run String := do
  let packet ← Packet.read path
  let tx := CoreTransaction.unpack packet.tx
  unless (← composed vault (tx.inputs.map (·.point)) tx.outputs) == tx do
    throw "the packet is not a Recovery transaction of this vault: version 2 and the descriptor's lock on every input"
  let amounts ← need packet.amounts "an input lacks its witness UTXO or the vault's witness script"
  let mut stacks := []
  for index in [:packet.tx.inputs.size] do
    stacks := stacks ++ [[.empty] ++ (← coldPair vault packet index) ++ [.empty, vault.witness]]
  let accepted ← core.inventory vault.script
  let mut spent := []
  for (input, index) in packet.tx.inputs.toList.zipIdx do
    let coin ← need (accepted.rows.find? fun row => row.coin.txid == input.txid && row.coin.vout == input.vout)
      s!"input {index} is not an unspent confirmed vault coin"
    unless item? amounts index == some coin.coin.amount do throw s!"input {index} states the wrong amount"
    spent := spent ++ [coin]
  let final := hexEncode (packet.final stacks)
  if let some out := out then writeText out (final ++ "\n")
  let (rows, mature) := maturity vault accepted spent
  let verdict ← read ((← core.call "testmempoolaccept" s!"[\"{final}\"]") |> array) "testmempoolaccept"
  let row ← need (item? verdict 0) "testmempoolaccept gave no result"
  let allowed ← read (field row "allowed" >>= bool) "allowed"
  let reason := (field row "reject-reason" >>= str).toOption.getD "none"
  let head := s!"recovery {packet.txid}: two cold signatures on each of {stacks.length} input(s)"
  unless allowed do
    throw ("\n".intercalate ([head] ++ rows ++ [s!"Bitcoin Core does not take it yet: {reason}" ++
      (if mature then "" else " (the lock has not matured)")]))
  let sent ← if broadcast then
      pure s!"broadcast {← read (str (← core.call "sendrawtransaction" s!"\"{final}\"")) "txid"}"
    else pure "accepted by Bitcoin Core's mempool test; not sent without --broadcast"
  return "\n".intercalate ([head] ++ rows ++ [sent])

end Operator.Recovery
