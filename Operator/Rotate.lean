import Operator.Retire
import Operator.WatchMemory

/-! `rotate` (`OPR-66`, `OPS-30`, `OPS-59`): the move from one vault to the next, in the order that its trigger asks
    for. It has three steps, and an audit record carries each to the next. After duress or a compromise the coins
    go first, and what the watch kept of the old guardians is deleted once the confirmed chain shows that the swept
    coins are gone. After any other trigger the next vault is checked first. -/

namespace Operator.Rotate

open Verifier

def triggers : List (String × Bool) :=
  [("duress", true), ("compromise", true), ("patch", false), ("dead-node", false), ("key-change", false),
   ("forgotten-pin", false), ("lost-recovery-key", false), ("full-history", false)]

/-- Coins by their outpoint, with their amounts. -/
abbrev Coins := List (String × Nat)

private def coinsOf (rows : List Row) : Coins := rows.map fun row => (row.coin.name, row.coin.amount)

private def sum (coins : Coins) : Nat := (coins.map (·.2)).sum

private def coinsJson (coins : Coins) : String := Json.row (coins.map fun (name, amount) => (name, toString amount))

private def readCoins (value : StrictJson.Value) : Option Coins := do
  let .object members := value | none
  members.toList.mapM fun (name, amount) => return (name, ← Json.nat amount)

/-- How the audit record names a vault, so that it can be read without the vault's folder. -/
structure Named where
  walletId : String
  manifestHash : String
  network : String
  descriptor : String

private def Named.of (vault : Sealed) : Named :=
  ⟨hexEncode vault.vault.walletId, vault.manifest.manifestHash, vault.vault.network, vault.manifest.vaultDescriptor⟩

private def Named.json (named : Named) : String :=
  Json.row [("wallet_id", Json.quote named.walletId), ("manifest_hash", Json.quote named.manifestHash),
    ("network", Json.quote named.network), ("vault_descriptor", Json.quote named.descriptor)]

private def Named.read (value : StrictJson.Value) : Option Named := do
  let text := fun name => (Json.field value name).bind Json.text
  return ⟨← text "wallet_id", ← text "manifest_hash", ← text "network", ← text "vault_descriptor"⟩

/-- A pair that was sent under the second PIN. -/
structure Sweep where
  time : Nat
  /-- The payment of the pair. It goes out only if the PIN was the first one. -/
  payment : String
  escape : String
  coins : List String

/-- What the audit record says of one vault. -/
structure Story where
  sweepFirst : Bool
  successor : Option Named
  sweeps : List Sweep := []
  /-- Every coin that a step saw on the confirmed chain. -/
  seen : Std.HashSet String := ∅
  /-- Every Escape that an earlier `rotate complete` saw there. -/
  shown : List String := []

/-- One line of the audit record, of whichever vault. -/
private inductive Step where
  | plan (vault : String) (sweepFirst : Bool) (successor : Option Named) (coins : Coins)
  | sweep (vault : String) (sweep : Sweep) (held : Coins)
  | look (vault : String) (coins : Coins)
  | complete (vault : String) (escape : Option String)

private def Step.read (line : StrictJson.Value) : Option Step := do
  let coins := fun name => (Json.field line name).bind readCoins
  let text := fun name => (Json.field line name).bind Json.text
  let txid := fun name => (text name).filter Status.isHash
  let optional := fun (name : String) {α : Type} (read : StrictJson.Value → Option α) => show Option (Option α) from
    match Json.field line name with
    | none | some .null => some none
    | some value => (read value).map some
  match ← text "step" with
  | "plan" =>
    let some (.bool sweepFirst) := Json.field line "sweep_first" | none
    let predecessor ← (Json.field line "predecessor").bind Named.read
    return .plan predecessor.manifestHash sweepFirst (← optional "successor" Named.read) (← coins "coins")
  | "sweep" =>
    let time ← (Json.field line "time").bind Json.nat
    return .sweep (← text "manifest_hash")
      ⟨time, ← txid "payment_txid", ← txid "escape_txid", (← coins "coins").map (·.1)⟩ (← coins "vault")
  | "look" => return .look (← text "manifest_hash") (← coins "coins")
  | "complete" => return .complete (← text "manifest_hash") (← optional "escape_txid" fun value => (Json.text value).filter Status.isHash)
  | _ => none

/-- Whether the audit record is there. It names the vault's coins, so it is a regular file that only its owner can
    read, and no link. -/
private def present (path : String) : Run Bool := do
  match ← Node.Secret.readSecretFile path 0 with
  | .error 1 => return false
  | .ok _ | .error 5 => return true
  | .error reason => throw (secretFault path 0 reason)

private def steps (path : String) : Run (List Step) := do
  unless ← present path do throw (secretFault path 0 1)
  return (Record.objects (← readText path)).filterMap Step.read

/-- The last plan of this vault, every sweep and every coin. -/
private def Story.read (path : String) (vault : Sealed) : Run Story := do
  let hash := vault.manifest.manifestHash
  let mut story : Story := { sweepFirst := false, successor := none }
  let mut planned := false
  for step in ← steps path do
    match step with
    | .plan own sweepFirst successor coins =>
      if own == hash then
        planned := true
        story := { story with sweepFirst, successor, seen := story.seen.insertMany (coins.map (·.1)) }
    | .sweep own sweep held =>
      if own == hash then
        story := { story with sweeps := story.sweeps ++ [sweep], seen := story.seen.insertMany (held.map (·.1)) }
    | .look own coins => if own == hash then story := { story with seen := story.seen.insertMany (coins.map (·.1)) }
    | .complete own escape => if own == hash then story := { story with shown := story.shown ++ escape.toList }
  unless planned do throw s!"{path} has no rotate plan of this vault"
  return story

/-- Adds one step, which is on the disk when this returns. -/
private def keep (path : String) (members : List (String × String)) (undone : String) : Run Unit := do
  let reason := s!"cannot write {path}: {undone}"
  let _ ← present path
  attempt (Record.append path (Json.row members)) reason
  unless ← Watch.settled path do throw reason

/-- The audit record's path. A file with the name of one of the watch's could be deleted as that. -/
private def recordPath (args : Args) : Run String := do
  let path ← args.one "record"
  if [".watch", ".watch.lock", ".watch.new"].any fun ending => ending.toList.reverse.isPrefixOf path.toList.reverse then
    throw s!"--record {path} has the name of a file of the watch"
  return path

private def sameFile (first second : String) : BaseIO Bool :=
  return (← Watch.target first) == (← Watch.target second)

/-- Whether a path is a folder or lies inside it. Neither need be there. -/
private def inside (folder path : String) : BaseIO Bool := do
  let folder := String.ofList (folder.toList.reverse.dropWhile (· == '/')).reverse
  let mut at_ := some (System.FilePath.mk path)
  for _ in [0:path.length + 1] do
    let some here := at_ | break
    if ← sameFile here.toString folder then return true
    at_ := here.parent
  return false

/-- The coins that a sweep of `swept` leaves where they are. -/
private def leftOut (coins : Coins) (height : Nat) (swept : List String) : String :=
  let swept := Std.HashSet.ofList swept
  let left := coins.filter (!swept.contains ·.1)
  if left.isEmpty then s!"It names every coin that is confirmed at height {height}." else
    "It leaves these coins where they are, and afterwards only Recovery moves them. An unconfirmed payment can have " ++
      "spent one of them already:" ++ String.join (left.map fun (name, amount) => s!"\n  {name} {amount} sat")

private def swept (packet : Psbt.Packet) : List String :=
  packet.tx.inputs.toList.map fun input => s!"{hexEncode (Psbt.reversed input.txid)}:{input.vout}"

private def told (text : String) (undone : String) (stream := IO.getStdout) : Run Unit := do
  unless ← Coordinator.write? stream (text ++ "\n") do throw s!"the report could not be written: {undone}"

/-- A small payment to a sealed Hot wallet, which carries an Escape of the vault. It goes out only under the first
    PIN. Its fee grows with its script, and above 24 sat/vB that is more than any difference between two dust limits.
    `POL-17` allows a vault without such a wallet. -/
private def compose (vault : Sealed) (core : Core) : Run Plan.Pair := do
  let dust := fun (script : ByteArray) => S25.dustThreshold script.data.toList
  let scripts ← vault.manifest.hotAllowlist.toList.mapM (scriptAt · 0)
  -- The sort keeps the order of equals.
  let some destination := (scripts.mergeSort fun one other => one.size < other.size ||
      (one.size == other.size && dust one ≤ dust other)).head?
    | throw "the Hot allowlist is empty, and an Escape goes only with a Hot payment"
  let network ← need (Node.Configuration.readNetwork vault.vault.network).toOption "the sealed set names no known network"
  Plan.spend vault core network destination (max 1 (dust destination))

/-- `rotate plan`: the coins, what each route can move, and the first line of the audit record. -/
def plan (args : Args) : Run String := do
  args.only 2 ["sealed", "trigger", "record", "core", "core-auth", "successor", "sweep"]
  let (directory, trigger) := (← args.one "sealed", ← args.one "trigger")
  let some (_, sweepFirst) := triggers.find? (·.1 == trigger)
    | misuse s!"--trigger is one of {", ".intercalate (triggers.map (·.1))}"
  let (path, out, next) := (← recordPath args, ← args.opt "sweep", ← args.opt "successor")
  let _ ← Core.named args
  if ← present path then
    if (← steps path).isEmpty then throw s!"{path} is there already and has no step of a rotation. Name a new file, or the one of an earlier rotation"
  if let some out := out then
    Plan.newFolder out "--sweep"
    if ← inside out path then throw "--record is --sweep or lies inside it"
  let vault ← Sealed.load directory
  let checked ← next.mapM (Retire.successor vault)
  if !sweepFirst && checked.isNone then
    throw ("this trigger needs the next vault before any coin moves: give its sealed folder with --successor. If somebody " ++
      "else may have a key or a PIN, the trigger is compromise")
  let core ← Core.open args
  let cold ← Recovery.Cold.live vault
  -- An unconfirmed spend that somebody else made must not hold the plan.
  let (tip, pair) ← tryCatch (do
      let pair ← compose vault core
      return (pair.tip, Except.ok pair)) fun reason => return (← core.inventory cold.script cold.network, .error reason)
  let (coins, hot) := (coinsOf tip.rows, !vault.manifest.hotAllowlist.isEmpty)
  let order := match sweepFirst, hot with
    | true, true => "First the sweep, then the next vault."
    | true, false => "First the coins, by Recovery, then the next vault."
    | false, true => "The next vault is there. The coins can move now."
    | false, false => "The next vault is there. Recovery moves each coin once it has matured."
  let sweep := match pair with
    | .ok pair => ["A sweep can be composed now.", leftOut coins tip.height (swept pair.escape)] ++
        if out.isSome then [pair.preview] else []
    | .error reason => [s!"NO SWEEP CAN BE COMPOSED NOW: {reason}"]
  told ("\n".intercalate ([s!"rotation of vault {hexEncode vault.vault.walletId} after {trigger}", order] ++
    (checked.map (·.2)).toList ++ Retire.routes vault (some (sum coins)) ++
    [s!"{sum coins} sat in {coins.length} coin(s) at height {tip.height}"] ++ sweep)) "nothing was written"
  if out.isSome && !pair.isOk then throw "no sweep can be composed: nothing was written"
  keep path [("step", Json.quote "plan"), ("time", toString (← Coordinator.unixNow)), ("predecessor", (Named.of vault).json),
    ("trigger", Json.quote trigger), ("sweep_first", toString sweepFirst),
    ("successor", (checked.map fun (next, _) => (Named.of next).json).getD "null"), ("height", toString tip.height),
    ("coins", coinsJson coins)] "the plan is not recorded"
  -- The record comes first: `rotate sweep` refuses a pair without it, and a second plan of the vault does no harm.
  if let (some out, .ok pair) := (out, pair) then
    tryCatch (pair.write vault out) fun reason =>
      throw (s!"{reason}. The plan is in {path}. Use nothing that is in the folder: the same command with a new one " ++
        "makes the sweep")
  return s!"the plan is in {path}\n" ++ match out with
    | some out => s!"wrote hot.psbt and escape.psbt of the sweep to {out}. Your signer signs both, then run rotate sweep, and " ++
        s!"then {if sweepFirst then "make" else "fund"} the next vault"
    | none => if hot then "wrote no sweep: --sweep makes one"
        else "wrote no sweep: this vault has none. Move each coin with recover once it has matured"

/-- `rotate sweep`: the signed pair under the second PIN. The coins that are confirmed are read before the display,
    because a deposit can have arrived since the plan (`OPS-59` step 2). -/
def sweep (vault : Sealed) (route : Coordinator.Route) (args : Args) (validSecs : Nat) : Run Bool := do
  let (path, hot, escape) := (← recordPath args, ← args.one "hot", ← args.one "escape")
  if ← sameFile path route.journal then throw "--record and --journal name the same file: nothing was sent"
  let _ ← Story.read path vault
  let cold ← Recovery.Cold.live vault
  Coordinator.submitSweep vault route hot escape validSecs fun payment escape => do
    let tip ← (← route.core).inventory cold.script cold.network
    let (held, names) := (coinsOf tip.rows, swept escape)
    let coins := names.zip (← need escape.amounts "an input lacks its witness UTXO")
    told (s!"THIS SWEEP ENDS THE VAULT {hexEncode vault.vault.walletId}. Under the second PIN the guardians lock down for " ++
      "good, and the coins of this pair go to the sealed escape wallet. Nothing takes it back, and no other route moves the " ++
      s!"whole vault. It needs {vault.threshold} guardians that are not locked down. With fewer, only Recovery is left.\n" ++
      s!"It moves {coins.length} coin(s) of {sum coins} sat, less the fee. {leftOut held tip.height names}") "nothing was sent"
    return do
      keep path [("step", Json.quote "sweep"), ("time", toString (← Coordinator.unixNow)),
        ("manifest_hash", Json.quote vault.manifest.manifestHash), ("payment_txid", Json.quote payment.txid),
        ("escape_txid", Json.quote escape.txid), ("coins", coinsJson coins), ("vault", coinsJson held)] "nothing was sent"

/-- The Spend of the authorization record with this commitment id, if it was one of this vault. One record can
    serve several vaults, and the display's first line names the vault. -/
private def sent (journal id : String) (vault : Sealed) : Run Sweep := do
  let own := s!"vault {hexEncode vault.vault.walletId} authorization "
  let found := (Record.objects (← readText journal)).find? fun line =>
    (Json.field line "commitment_id").bind Json.text == some id &&
      ((Json.field line "display").bind Json.text).any (begins · own) && (Json.field line "outpoints_v1").isSome
  let line ← need found "--journal has no Spend of this vault with the id of --request"
  let read : Option Sweep := do
    let [payment, escape] ← ((← (Json.field line "txids").bind Json.items).toList.mapM Json.text) | none
    let coins ← (← (Json.field line "outpoints_v1").bind Json.items).toList.mapM fun point => do
      let bytes ← hexDecode (← Json.text point)
      guard (bytes.size == 36)
      let vout := (List.range 4).foldl (fun total index => total + (Node.Secret.byteAt bytes (32 + index)).toNat * 256 ^ index) 0
      return s!"{hexEncode (Psbt.reversed (bytes.extract 0 32))}:{vout}"
    guard (!coins.isEmpty && Status.isHash payment && Status.isHash escape)
    return ⟨← (Json.field line "time").bind Json.nat, payment, escape, coins⟩
  need read "--journal has no readable coins for the id of --request"

/-- What the confirmed chain shows of the sweeps whose coins are gone. -/
private structure Trace where
  /-- Those of their transactions that are in a block. -/
  found : List String := []
  /-- The height of a block that could not be read. Whether an earlier one has the others is then unknown. -/
  cut : Option Nat := none

/-- The sweeps whose coins are all gone from the confirmed chain, the last one first. -/
private def Story.gone (story : Story) (left : Coins) : List Sweep :=
  let left := Std.HashSet.ofList (left.map (·.1))
  story.sweeps.reverse.filter fun sweep => !sweep.coins.any left.contains

/-- Whether this block of the active chain has the transaction. -/
private def inBlock (core : Core) (txid : String) (block : Nat) : Run Bool := do
  let raw ← core.ask "getrawtransaction" s!"\"{txid}\",false,\"{Node.BackendJson.display block}\"" (hex := true) fun reply =>
    Node.Rpc.optional (-5) do liftExcept (Node.BackendJson.hex (← reply) >>= (Node.Backend.parseRaw · (keepStacks := false)))
  let some raw := raw | return false
  unless Node.BackendJson.display raw.id == txid do throw "Bitcoin Core gave another transaction"
  return true

/-- The most outputs of an Escape that are looked at one by one. The blocks show the Escape too. -/
private def outputLimit : Nat := 100

/-- How far the median time past of a sweep's block can lie before the time that the record has. It trails the block's
    own time by six blocks, which can be slow ones. -/
private def margin : Nat := 24 * 3600

/-- Looks for the Escape among the unspent outputs, and then for both transactions of each sweep block by block,
    with calls of `OPR-32`'s closed set alone: whether a block has one of them, and not what else it has. -/
private def trace (core : Core) (story : Story) (tip : Accepted) : Run Trace := do
  let left := coinsOf tip.rows
  let gone := story.gone left
  for { escape, .. } in gone do
    let mut shown := false
    for vout in [0:outputLimit] do
      if shown then break
      -- An unconfirmed spend hides the output here. Its block does not.
      shown := (← core.get "gettxout" s!"\"{escape}\",{vout},true" fun row => do
        if row matches .null then return false
        return 0 < (← Node.BackendJson.field row "confirmations" >>= Node.BackendJson.nat))
    if shown then return { found := [escape] }
  let some since := (gone.map (·.time)).min? | return {}
  -- The change of a payment is a coin of the vault only once the payment is in a block.
  let mut found := (gone.map (·.payment)).filter fun payment => left.any (begins ·.1 (payment ++ ":"))
  let wanted := gone.flatMap fun sweep => [sweep.escape, sweep.payment]
  let mut (height, block) := (tip.height, tip.block)
  let _ ← Coordinator.write? IO.getStderr
    s!"reading the confirmed blocks back from height {height} for the transactions of the sweep\n"
  let tried := fun {α : Type} (action : Run α) => tryCatch (some <$> action) fun _ => pure none
  repeat
    let some (time, parent) ← tried (core.header id block height) | return { found, cut := some height }
    let mut whole := true
    for txid in wanted do
      match ← tried (inBlock core txid block) with
      | some true => found := txid :: found
      | some false => pure ()
      | none => whole := false
    if gone.any fun sweep => found.contains sweep.escape then return { found }
    unless whole do return { found, cut := some height }
    let some parent := parent | return { found }
    if height == 0 || time + margin < since then return { found }
    height := height - 1
    block := parent
  throw "unreachable"

private def later : String := "Keep the watch running and run this again later"

/-- The sweep that settled and whether the chain shows its Escape, or what is missing and what to do. No refusal
    asks for a later run where none can end otherwise. -/
private def judge (story : Story) (left : Coins) (trace : Trace) : Except (String × String) (Sweep × Bool) := do
  -- An earlier sweep can have been the one that went out. Only its Escape says so. A reorganisation can undo what an
  -- earlier run saw, so that counts only where a block cannot be read, and not when a payment took one of the coins.
  let paid := fun (sweep : Sweep) => story.sweeps.any fun other =>
    trace.found.contains other.payment && other.coins.any sweep.coins.contains
  let shown := fun (sweep : Sweep) => trace.found.contains sweep.escape ||
    (trace.cut.isSome && story.shown.contains sweep.escape && !paid sweep)
  if let some sweep := (story.gone left).find? shown then return (sweep, true)
  let some sweep := story.sweeps.getLast?
    | throw ("the record has no sweep of this vault, and --request names none",
        "Keep the watch running. If freeze or spend submit sent the sweep, name it with --request")
  let there := Std.HashSet.ofList (left.map (·.1))
  let waiting := (sweep.coins.filter there.contains).length
  if waiting > 0 then throw (s!"{waiting} coin(s) of the last sweep are not spent on the confirmed chain", later)
  if trace.found.contains sweep.payment then
    throw ("the chain has the payment of the pair, so nothing was swept. THE VAULT CAN STILL BE OPEN",
      "Keep the watch running. A sweep of what is left begins with rotate plan, unless the vault is " ++
        "locked down: then only Recovery moves it")
  -- Such a coin can be the change of a payment that is still in the mempool, and so can the sweep.
  let unseen := (sweep.coins.filter (!story.seen.contains ·)).length
  if unseen > 0 then
    let unseen := s!"{unseen} coin(s) of the last sweep were never seen on the confirmed chain"
    match trace.cut with
    | none => throw (s!"{unseen}, and no block since the sweep has the Escape", s!"{later}. If the transaction that " ++
        "makes them can no longer confirm, begin again with rotate plan")
    | some cut => throw (s!"{unseen}. Whether the chain has the Escape is unknown, because this Bitcoin Core did not give the " ++
        s!"block at height {cut}", "Keep the watch running. A Bitcoin Core that still has the blocks since the sweep can answer")
  return (sweep, false)

/-- What stays with the Operator (`OPS-30`, `OPS-59`, `OPR-66`). -/
private def duties : List String := [
  "What is yours to do:",
  "- Pay nothing to the old address any more, and tell everybody who has it. receive --retire marks it on this desk.",
  "- Keep the old sealed folder and at least two of its recovery keys. A late deposit still arrives there. balance shows",
  "  it, and recover moves it once it has matured.",
  "- Never use a key of the old vault again. The record lists them.",
  "- Choose both PINs of the next vault anew. Neither may be one of the old PINs, not even with the two swapped, and",
  "  neither may belong to any other vault. No program checks this."]

/-- What is said of the sweep that settled. The Escape is named as confirmed only when the chain shows it. -/
private def outcome (height : Nat) (trace : Trace) : Option (Sweep × Bool) → String
  | none => s!"At height {height} the vault holds no coin on the confirmed chain."
  | some (sweep, true) =>
    let proved := match trace.cut with
      | none => s!"Its Escape {sweep.escape} is confirmed."
      | some cut => s!"An earlier run saw its Escape {sweep.escape} confirmed. This run did not see it, because this " ++
          s!"Bitcoin Core did not give the block at height {cut}."
    s!"At height {height} all {sweep.coins.length} coin(s) of the sweep are spent on the confirmed chain. {proved} Look in " ++
      "the escape wallet for what arrived."
  | some (sweep, false) =>
    let unproved := match trace.cut with
      | none => s!"THE CHAIN DOES NOT SHOW THE ESCAPE {sweep.escape}. No block since the sweep has it or the payment of the " ++
          "pair, so another transaction took the coins."
      | some cut => s!"WHETHER THE CHAIN HAS THE ESCAPE {sweep.escape} IS UNKNOWN, and so it is with the payment of the pair: " ++
          s!"this Bitcoin Core did not give the block at height {cut}. One that still has the blocks since the sweep can " ++
          "answer: run this again with it."
    s!"At height {height} all {sweep.coins.length} coin(s) of the last sweep are spent on the confirmed chain. {unproved} THE " ++
      "VAULT CAN STILL BE OPEN. Look in the escape wallet, and ask every guardian's /healthz for the Lockdown with status, " ++
      "before you end the watch for good."

/-- `rotate complete`: what the confirmed chain shows. What a guardian reports, and what the mempool holds, proves
    nothing here. What the watch kept is deleted only in a sweep-first rotation, and no watch of that record can
    start before the end is recorded and told. False when the coins are gone and the chain does not show the Escape:
    that is inconclusive, and the report goes to standard error (`OPR-4`). -/
def complete (args : Args) : Run Bool := do
  args.only 2 ["sealed", "record", "core", "core-auth", "journal", "request", "successor"]
  let (directory, path) := (← args.one "sealed", ← recordPath args)
  let (journal, request, next) := (← args.opt "journal", ← args.opt "request", ← args.opt "successor")
  let _ ← Core.named args
  if request.isSome && journal.isNone then misuse "--request needs --journal"
  let vault ← Sealed.load directory
  let story ← Story.read path vault
  if story.sweepFirst && journal.isNone then
    throw ("this rotation deletes what the watch kept beside the record of your requests: name that record with --journal")
  -- A wrong name would leave the watch's file where it is.
  let _ ← Status.journalRows journal
  if let some journal := journal then
    if ← sameFile path journal then throw "--record and --journal name the same file"
  let story ← match journal, request with
    | some journal, some id => do
      -- It is the last one now. The payment of another pair can still have taken its coins.
      let named ← sent journal id vault
      pure { story with sweeps := story.sweeps.filter (·.escape != named.escape) ++ [named] }
    | _, _ => pure story
  let checked ← next.mapM (Retire.successor vault)
  let core ← Core.open args
  let cold ← Recovery.Cold.live vault
  let tip ← core.inventory cold.script cold.network
  let (left, hash) := (coinsOf tip.rows, ("manifest_hash", Json.quote vault.manifest.manifestHash))
  let undone := "nothing was deleted"
  keep path [("step", Json.quote "look"), ("time", toString (← Coordinator.unixNow)), hash, ("height", toString tip.height),
    ("coins", coinsJson left)] undone
  let traced ← trace core story tip
  let routine := !story.sweepFirst && story.sweeps.isEmpty
  let settled ← match judge story left traced with
    | .ok settled => pure (some settled)
    | .error (reason, advice) =>
      if routine && left.isEmpty then pure none else
        let (reason, advice) := if routine then (s!"the vault still holds {left.length} coin(s)", later) else (reason, advice)
        throw s!"at height {tip.height} {reason}. The rotation is not complete, and nothing was deleted. {advice}"
  let deletes := journal.filter fun _ => story.sweepFirst
  let successor := (checked.map fun (next, _) => Named.of next) <|> story.successor
  let wallets ← Retire.wallets vault
  let conclusive := settled.all (·.2)
  let finish := fun (deleted : Option Bool) => show Run Bool from do
    keep path [("step", Json.quote "complete"), ("time", toString (← Coordinator.unixNow)), hash,
      ("height", toString tip.height),
      ("escape_txid", ((settled.filter (·.2)).map fun (sweep, _) => Json.quote sweep.escape).getD "null"),
      ("swept", Json.array ((settled.map (·.1.coins)).getD [] |>.map Json.quote)), ("left", coinsJson left),
      ("burned", Json.row ((Retire.keys vault).map fun (name, key) => (name, Json.quote key))),
      ("wallets", Json.row (wallets.map fun wallet => (wallet.name, Json.array (wallet.expressions.map Json.quote)))),
      ("successor", (successor.map Named.json).getD "null"), ("watch_file_deleted", toString (deleted == some true))]
      ((if deleted == some true then "the watch's file is deleted already, and the next run finds none: " else "") ++ "run this again")
    let watched := match deleted with
      | none => ["The watch of the old vault goes on for as long as it can still get coins."]
      | some found => (if found then ["Deleted what the watch kept of the old guardians beside --journal."] else [
        "NO FILE OF A WATCH WAS BESIDE --journal, AND NOTHING WAS DELETED. Unless an earlier run of this step deleted it or",
        "you moved it away, the watch of the old vault used another --journal or none, or never ran. Run this again with the",
        "--journal that the watch was given, by the same name."]) ++ [
        "THIS PROGRAM CANNOT FIND a watch on another machine, one with another --journal or with none, or a timer that starts",
        "one later. End them all, and delete the .watch file beside every other record, the --log files of the watch and what",
        "your own programs kept of its alerts."]
    let held := if left.isEmpty then []
      else ["The old vault still holds coins. If it is locked down, only Recovery moves them:", cold.report tip]
    let ending := if successor.isNone then
        "This step is done and in the record. THE ROTATION IS NOT COMPLETE before the next vault exists. Make it, then run " ++
          "this again with --successor."
      else "The rotation is in the record. This program did not look whether the next vault holds coins: see balance."
    told ("\n".intercalate ([outcome tip.height traced settled] ++ watched ++ (checked.map (·.2)).toList ++ held ++ duties ++
      [ending])) "what the record has stands" (if conclusive then IO.getStdout else IO.getStderr)
    return conclusive
  match deletes with
  | none => finish none
  | some journal => Watch.forget vault journal (finish ∘ some)

def help : String :=
  "rotate moves you from one vault to the next. --sealed is the old vault in every step.\n" ++
  "After duress or a compromise the coins are swept first and the next vault is made afterwards. A lost key that somebody\n" ++
  "else may have is a compromise, and so is a guardian release that is known to be compromised. After any other trigger the\n" ++
  "next vault has to be there first, and --successor is needed.\n" ++
  "plan lists the coins, says what each route can move and starts the audit record. With --sweep it writes a pair for the\n" ++
  "sweep into a new folder. Your signer signs both.\n" ++
  "sweep sends the signed pair. IT ENDS THE OLD VAULT. It asks for the word SPEND and then for the PIN, which has to be the\n" ++
  "second one. With the first PIN the guardians send the small payment of the pair and nothing else.\n" ++
  "complete looks at the confirmed chain. Once every coin of a sweep is gone from it, a rotation after duress or a\n" ++
  "compromise deletes what the watch kept of the old guardians beside --journal. A coin counts as gone only if an earlier\n" ++
  "step saw it there, or if the chain shows the Escape. With the payment of the pair there nothing was swept, and it\n" ++
  "refuses: THE VAULT CAN STILL BE OPEN. End the watch first. Other rotations delete nothing. If freeze or spend submit\n" ++
  "sent the sweep, --request names it by the commitment id that the command printed.\n" ++
  "complete exits 0 once the end is in the record. If the coins are gone and neither the chain nor an earlier run shows\n" ++
  "the Escape, that is inconclusive: the deletion and the record stand, the whole report goes to standard error, and the\n" ++
  "exit status is 1.\n" ++
  "--record is an audit file that each step adds to. Only you may be able to read it, and it names your coins."

end Operator.Rotate
