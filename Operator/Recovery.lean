import Operator.Plan
import S25Core.Recovery

/-! Recovery from the cold artifacts: the sealed set or its descriptor backup alone, two of the three
    recovery keys and the operator's own Bitcoin Core. No guardian takes part. -/

namespace Operator.Recovery

open Verifier
open Node.BackendJson (field array nat str bool)
open Psbt (Coin Packet)
open Compose (Fees)

/-- What Recovery and `balance` need of a vault, all of it in the descriptor backup (`OPR-74`). -/
structure Cold where
  template : VaultTemplate
  network : Node.Configuration.Network
  witness : ByteArray
  script : ByteArray
  /-- The recovery keys with their derivation values, for `recover plan` alone (`OPR-94`). -/
  signers : Psbt.Signers := []

/-- A sealed set that every command takes, seen from its cold side. -/
def Cold.live (vault : Sealed) : Run Cold := do
  let network ← need (Node.Configuration.readNetwork vault.vault.network).toOption "the sealed set names no known network"
  return { template := vault.vault.template, network, witness := vault.witness, script := vault.script }

/-- `OPS-23`: a sealed set, whose descriptor backup must be there and agree with it, or that file alone. A set
    sealed before the current integer, nesting and size limits, or with a channel key that two guardians
    share, still recovers (`OPR-12`, `OPR-74`). `live` takes a sealed set as every other command does.
    `composing` reads the wallet policy file too, the set's own or the one of `--wallet-policy`. -/
def Cold.load (args : Args) (live := false) (composing := false) : Run Cold := do
  let (template, network, signers) ← match ← args.opt "sealed", ← args.opt "backup", ← args.opt "wallet-policy" with
    | some directory, none, none => do
      let vault ← Sealed.load directory (cold := !live)
      let network ← if live then pure vault.vault.network else vault.descriptorBackup (cold := true)
      pure (vault.vault.template, network, ← if composing then vault.recoverySigners (cold := !live) else pure [])
    | none, some path, policy => do
      let (descriptor, network) ← readDescriptorBackup path (cold := true)
      let template ← need (coldTemplate descriptor).toOption s!"{path}: its vault_descriptor is no vault of this program"
      pure (template, network, (← policy.mapM (readPolicy · network template)).getD [])
    | none, none, _ => misuse "--sealed or --backup is required"
    | _, _, _ => misuse "--sealed goes with neither --backup nor --wallet-policy"
  let network ← need (Node.Configuration.readNetwork network).toOption "the descriptor backup names no known network"
  let witness ← need (decodeTemplate template) "the vault template has no witness script"
  return { template, network, witness, script := p2wsh witness, signers }

def composed (lock : Nat) (points : List S25.Outpoint) (outputs : List S25.Output) : Run S25.UnsignedTx :=
  need (S25.recoveryTransaction lock points outputs)
    "no Recovery transaction: the descriptor's lock is not a relative time lock, or a side is empty"

/-- BIP68: a time lock matures when the tip's median time past reaches that of the block before the coin's,
    plus the lock. Both times are the inventory's evidence (`OPR-62`). -/
private def Cold.due (vault : Cold) (row : Row) : Nat := row.since + lockSecs vault.template.recoveryTimelock

private def Cold.mature (vault : Cold) (tip : Accepted) (row : Row) : Bool :=
  vault.due row ≤ tip.time && !row.immature tip.height

private def Cold.line (vault : Cold) (tip : Accepted) (row : Row) : String :=
  let due := vault.due row
  s!"coin {row.coin.name} {row.coin.amount} sat: spendable at median time past {due}, " ++
    (if tip.time < due then s!"{due - tip.time} s after the tip's {tip.time}" else s!"0 s left, reached at the tip's {tip.time}") ++
    s!"; confirmed at height {row.coin.height}" ++
    (if row.immature tip.height then s!"; a coinbase output, not before height {row.coin.height + 99}" else "")

/-- `OPR-62`: the accepted tip, every coin with its maturity, and the earliest one. -/
def Cold.report (vault : Cold) (tip : Accepted) : String :=
  let first := tip.rows.foldl (fun first row => min first (vault.due row)) (tip.rows.head?.elim 0 vault.due)
  "\n".intercalate (s!"tip height {tip.height}, median time past {tip.time}" :: tip.rows.map (vault.line tip) ++
    [if tip.rows.isEmpty then "the vault holds no confirmed coin" else s!"earliest maturity at median time past {first}"])

/-- `OPR-63`: warns at 2/3 and 5/6 of the vault's own lock, by the coin that is nearest to its maturity. -/
def Cold.nag (vault : Cold) (tip : Accepted) : Run Unit := do
  let some first := (tip.rows.map vault.due).min? | return
  let lock := lockSecs vault.template.recoveryTimelock
  let past := lock - (first - tip.time)
  if 2 * lock ≤ 3 * past then
    Coordinator.warn (s!"a coin is past {if 5 * lock ≤ 6 * past then "5/6" else "2/3"} of the vault's timelock. Once the " ++
      "lock has run out, two recovery keys can spend it. Refresh the vault")

/-- `OPR-37`: the destination is parsed here and bound to the vault's network, so no backend can name another. -/
private def Cold.destination (vault : Cold) (address : String) : Run ByteArray :=
  let network := match vault.network with
    | .bitcoin => "bitcoin"
    | .signet => "signet"
    | .regtest => "regtest"
  need (readPayee network address) s!"--to is no address on {network} that this program can pay"

/-- `CHN-34`'s `W_R`: the heaviest witness of one Recovery-path input. -/
def recoveryWitness (template : VaultTemplate) : Nat := 34 * template.nodeKeys.length + 304

private def Cold.size (vault : Cold) (inputs : Nat) (outputs : List ByteArray) : Nat :=
  finalizedVsize (recoveryWitness vault.template) inputs outputs

/-- What a Recovery is composed with once the coins are known. -/
private structure Terms where
  vault : Cold
  tip : Accepted
  script : ByteArray
  /-- Bitcoin Core's quotes. Only `--fee` can do without them (`OPR-36`). -/
  fees : Option Fees
  /-- `--fee`, which replaces the rate. -/
  fixed : Option Nat

private def Terms.size (t : Terms) (inputs : Nat) : Nat := t.vault.size inputs [t.script]

private def Terms.fee (t : Terms) (inputs : Nat) : Nat := t.fixed.getD (t.fees.elim 0 (·.rate) * t.size inputs)

def value (rows : List Row) : Nat := Compose.total (rows.map (·.coin))

/-- `OPR-35`'s two bounds. Each input carries its whole creating transaction. -/
private def Terms.fits (t : Terms) (rows : List Row) : Bool :=
  t.size rows.length ≤ maximumVsize && (rows.map (·.size)).sum ≤ Compose.parentLimit

/-- `CHN-19`: the one output must reach its own script's dust threshold. -/
private def Terms.pays (t : Terms) (rows : List Row) : Bool :=
  t.fee rows.length + S25.dustThreshold t.script.data.toList ≤ value rows

/-- Why these coins make no Recovery now. -/
private def Terms.refusal (t : Terms) (rows : List Row) : Option String :=
  let young := (rows.filter (!t.vault.mature t.tip ·)).length
  if 0 < young then some s!"{young} of {rows.length} coin(s) cannot move yet; the report says when each can"
  else if !t.fits rows then
    some (s!"{rows.length} coin(s) make a transaction of {t.size rows.length} vB with {(rows.map (·.size)).sum} bytes of " ++
      s!"previous transactions: at most {maximumVsize} and {Compose.parentLimit} fit")
  else if !t.pays rows then
    some (s!"the coins hold {value rows} sat: too little for a {t.fee rows.length} sat fee and a " ++
      s!"{S25.dustThreshold t.script.data.toList} sat output. --fee SATS sets another fee")
  else none

/-- `OPR-72`: coins that can be recovered now, by value descending and within both bounds. Without `--fee` each
    is worth more than its own input costs. With it, coins are added while the rate stays at the floor or
    above, and beyond that, or when the floor is unknown, only as far as the set needs to compose. -/
private def Terms.ready (t : Terms) (rows : List Row) : List Row :=
  let ripe := (rows.filter (t.vault.mature t.tip)).mergeSort fun a b => b.coin.amount ≤ a.coin.amount
  let marginal := t.fees.elim 0 (·.rate) * (4 * 41 + recoveryWitness t.vault.template)
  let worth := if t.fixed.isSome then ripe else ripe.filter fun row => marginal < 4 * row.coin.amount
  -- `count` and `parents` keep this linear in a vault of any size.
  let (_, _, _, taken) := worth.foldl (init := (0, 0, 0, [])) fun (count, parents, sum, taken) row =>
    let more := t.size (count + 1)
    let fee := t.fee count
    let wanted := t.fixed.isNone || t.fees.any (·.floor * more ≤ fee) || sum < fee + S25.dustThreshold t.script.data.toList
    if more ≤ maximumVsize && parents + row.size ≤ Compose.parentLimit && wanted then
      (count + 1, parents + row.size, sum + row.coin.amount, row :: taken)
    else (count, parents, sum, taken)
  taken.reverse

/-- `OPR-72`: the fee, its rate over the largest size and its share of the coins, with the two warnings. An unknown floor
    has none. -/
private def shown (fees : Option Fees) (fee size funds : Nat) : Run String := do
  if funds < 10 * fee then Coordinator.warn "the fee is above a tenth of the coins spent"
  if let some floor := (fees.map (·.floor)).filter (fee < · * size) then
    Coordinator.warn (s!"the fee is below this Bitcoin Core's floor of {floor} sat/vB: " ++
      "its mempool does not take the transaction until the floor falls")
  let decimal := fun (hundredths : Nat) => s!"{hundredths / 100}.{hundredths / 10 % 10}{hundredths % 10}"
  return s!"fee {fee} sat, {decimal (100 * fee / size)} sat/vB over {size} vB, {decimal (10000 * fee / funds)}% of the coins spent"

private def told (text : String) : Run Unit := do
  unless ← Coordinator.write? IO.getStdout (text ++ "\n") do throw "the report could not be written: nothing was written or sent"

def plan (vault : Cold) (core : Core) (coins : List String) (address : String) (fixed : Option Nat) (out : String) :
    Run String := do
  let named ← coins.mapM parseOutpoint
  unless named.Nodup do misuse "--coin names one coin twice"
  let script ← vault.destination address
  newFile out
  discard <| core.chain vault.network
  let tip ← core.inventory vault.script vault.network
  told (vault.report tip)
  if tip.rows.isEmpty then throw "there is nothing to recover"
  let chosen := tip.rows.filter fun row => named.isEmpty || named.contains (row.coin.txid, row.coin.vout)
  for (txid, vout) in named do
    unless chosen.any fun row => row.coin.txid == txid && row.coin.vout == vout do
      throw s!"--coin {hexEncode (Psbt.reversed txid)}:{vout} is not an unspent confirmed vault coin"
  let fees ← tryCatch (some <$> Plan.fees core) fun reason => do
    if fixed.isNone then throw s!"{reason}. --fee SATS sets a whole fee and needs no quote"
    Coordinator.warn s!"{reason}. The floors of its mempool are unknown, so it may not take the transaction"
    return none
  let terms : Terms := { vault, tip, script, fees, fixed }
  if let some reason := terms.refusal chosen then
    unless named.isEmpty do throw reason
    let ready := terms.ready chosen
    if ready.isEmpty || (terms.refusal ready).isSome then
      throw s!"{reason}. No set of these coins can be recovered now at this fee"
    throw s!"{reason}. These can be recovered now: {" ".intercalate (ready.map fun row => s!"--coin {row.coin.name}")}"
  let fee := terms.fee chosen.length
  let line ← shown fees fee (terms.size chosen.length) (value chosen)
  let coins := Compose.canonical (← core.parented chosen)
  let tx ← composed vault.template.recoveryTimelock (coins.map fun coin => ⟨CoreTransaction.txidNumber coin.txid, coin.vout⟩)
    [⟨script.data.toList, value chosen - fee⟩]
  let packet ← need (Packet.build tx coins vault.witness vault.signers) "the Recovery transaction does not encode"
  writeNew out (packet.text ++ "\n")
  return "\n".intercalate [s!"recovery {packet.txid} version {tx.version} sequence {vault.template.recoveryTimelock} on " ++
    s!"{coins.length} input(s), {value chosen - fee} sat to {address}",
    line ++ (if fixed.isSome then ", from --fee" else if fees.any (·.estimated) then ", from the backend's estimate"
      else ", from the backend's floors alone"),
    "unsigned: two of the three recovery keys sign it before recover finalize"]

/-- The first two recovery keys, in descriptor order, whose signatures verify on an input. libsecp256k1 takes
    no signature but strict DER with a low S. -/
private def coldPair (vault : Cold) (packet : Packet) (index : Nat) : Run (List ByteArray) := do
  let mut found := []
  for key in vault.template.recoveryKeys do
    let point ← hexBytes key 33 "recovery key"
    if ← packet.signedBy index point then
      if let some der := packet.signature index point then found := found ++ [der.push 1]
  unless found.length ≥ 2 do
    throw s!"input {index} carries {found.length} valid recovery signature(s); Recovery needs 2"
  return found.take 2

/-- Bitcoin Core's reason in closed words (`OPR-8`). -/
private def rejection (reason : String) : String :=
  (["non-BIP68-final", "min relay fee not met", "mempool min fee not met", "txn-mempool-conflict", "insufficient fee",
    "missing-inputs", "bad-txns-inputs-missingorspent", "bad-txns-premature-spend-of-coinbase", "dust", "max-fee-exceeded"].find? (· == reason)).getD
    "for a reason that this program does not know"

/-- Checks that the packet is this vault's Recovery and nothing else, and looks for its own transaction, which an
    earlier run may have sent. Then its coins must be unspent, and Core says whether the chain takes it. It is
    sent only with `--broadcast yes` (`OPR-75`). -/
def finalize (vault : Cold) (core : Core) (path out : String) (broadcast : Bool) : Run String := do
  newFile out
  let packet ← Packet.read path
  let tx := CoreTransaction.unpack packet.tx
  let points := tx.inputs.map (·.point)
  unless points.Nodup && tx.outputs.length == 1 && (← composed vault.template.recoveryTimelock points tx.outputs) == tx do
    throw "the packet is not a Recovery transaction of this vault: version 2, one output and the descriptor's lock on every input"
  unless packet.proven && (List.range points.length).all (fun index => (packet.signing index).any (·.2.1 == vault.witness)) do
    throw "an input lacks its full previous transaction, states another output than it gives, or is not this vault's"
  let amounts ← need packet.amounts "an input lacks its witness UTXO or the vault's witness script"
  let pairs ← (List.range points.length).mapM (coldPair vault packet)
  let final := hexEncode (packet.final (pairs.map fun pair => [.empty] ++ pair ++ [.empty, vault.witness]))
  let head := s!"recovery {packet.txid}: two cold signatures on each of {points.length} input(s)"
  discard <| core.chain vault.network
  let found ← core.call "gettxout" s!"\"{packet.txid}\",0,true"
  unless found matches .null do
    unless some (← read (Node.Backend.output found) "gettxout") == packet.tx.outputs[0]? do
      throw "unexpected Bitcoin Core reply: another output under this transaction's id"
    let depth ← read (field found "confirmations" >>= nat) "confirmations"
    writeNew out (final ++ "\n")
    return "\n".intercalate [head, (if depth == 0 then "Bitcoin Core's mempool holds it already" else
      s!"it is in Bitcoin Core's chain already, with {depth} confirmation(s)") ++ ": this run sent nothing"]
  let tip ← core.inventory vault.script vault.network
  let spent ← (packet.tx.inputs.toList.zip amounts).zipIdx.mapM fun ((input, amount), index) => do
    let row ← need (tip.rows.find? fun row => row.coin.txid == input.txid && row.coin.vout == input.vout)
      s!"input {index} is not an unspent confirmed vault coin"
    unless amount == row.coin.amount do throw s!"input {index} states the wrong amount"
    return row
  let fee := value spent - (packet.tx.outputs.foldl (fun sum output => sum + output.amount) 0)
  let fees ← tryCatch (some <$> Plan.fees core) fun _ => return none
  let line ← shown fees fee (vault.size spent.length (packet.tx.outputs.toList.map (·.script))) (value spent)
  told ("\n".intercalate (head :: spent.map (vault.line tip) ++ [line]))
  writeNew out (final ++ "\n")
  let verdict ← read ((← core.call "testmempoolaccept" s!"[\"{final}\"]") |> array) "testmempoolaccept"
  let row ← need (item? verdict 0) "testmempoolaccept gave no result"
  unless ← read (field row "allowed" >>= bool) "allowed" do
    throw (s!"Bitcoin Core does not take it: {rejection ((field row "reject-reason" >>= str).toOption.getD "")}" ++
      (if spent.all (vault.mature tip) then "" else " (the lock has not matured)") ++ s!". {out} keeps the transaction")
  unless broadcast do return "accepted by Bitcoin Core's mempool test; not sent without --broadcast yes"
  tryCatch (discard <| core.call "sendrawtransaction" s!"\"{final}\"") fun reason =>
    throw s!"{reason}. It may have been sent: repeat recover finalize with a new --out, which looks for it first"
  return s!"broadcast {packet.txid}"

end Operator.Recovery
