import Operator.Coordinator
import Operator.Inventory
import Operator.Notice

/-! `spend plan` and `refresh plan`: the composition from one accepted bracket (`OPR-33` to `OPR-39`,
    `OPR-65`, `OPR-83`, `OPR-84`). Nothing here opens a signing secret or sends anything. -/

namespace Operator.Plan

open Verifier
open Compose (Fees Form Pick Terms canonical)
open Node.BackendJson (J Read array field field? nat hash hex amount display)
open Psbt (Coin Packet)

/-- `OPR-34`: what the operator does before any other request, with no cause and no advice to wait. -/
def reconcile : String :=
  ". Send no new request until an independent check of the chain accounts for every coin of the vault"

/-- `OPR-36`: one snapshot after the inventory was accepted. -/
def fees (core : Core) : Run Fees := do
  let estimate ← core.get "estimatesmartfee" "6,\"CONSERVATIVE\"" fun row => (field? row "feerate").mapM amount
  core.get "getmempoolinfo" "" fun row => do
    let pool ← field row "mempoolminfee" >>= amount
    let highest := max (estimate.getD 0) (max pool (← field row "incrementalrelayfee" >>= amount))
    return ⟨(highest + 999) / 1000, (max pool (← field row "minrelaytxfee" >>= amount) + 999) / 1000⟩

/-- `OPR-32`: the one mempool transaction that spends an outpoint, with its claimed txid. -/
private def spender (core : Core) (point : Node.Backend.Point) : Run (Option (Nat × Node.Backend.Raw)) :=
  core.get "gettxspendingprevout" (s!"[\{\"txid\":\"{display point.1}\",\"vout\":{point.2}}]," ++
      "{\"mempool_only\":true,\"return_spending_tx\":true}") (hex := true) fun reply => do
    let [row] ← array reply | throw .malformed
    let .object members := row | throw .malformed
    unless (← field row "txid" >>= hash, ← field row "vout" >>= nat) == point do throw .malformed
    match members.size, field? row "spendingtxid", field? row "spendingtx" with
    | 2, none, none => return none
    | 4, some id, some bytes => return some (← hash id, ← Node.Backend.parseRaw (← hex bytes))
    | _, _, _ => throw .malformed

/-- One SIGHASH_ALL signature with its last byte. -/
private def signed (key digest item : ByteArray) : BaseIO Bool := do
  unless item.size > 1 && Node.Secret.byteAt item (item.size - 1) == 1 do return false
  return (← Node.Secret.verifySignature key (item.extract 0 (item.size - 1)) digest) matches .valid

/-- `CHN-9`, `CHN-11` and `CHN-13`: a complete Normal-path witness. The nodes' signatures are in descriptor
    order, so each one looks for its key after the key of the one before. -/
private def normal (vault : Sealed) (user : ByteArray) (nodes : List ByteArray) (digest : ByteArray)
    (stack : List ByteArray) : BaseIO Bool := do
  let quorum := vault.threshold
  let dummy :: rest := stack | return false
  unless dummy.isEmpty && rest.length == quorum + 3 && rest.drop (quorum + 1) == [⟨#[1]⟩, vault.witness] do return false
  unless ← signed user digest ((item? rest quorum).getD .empty) do return false
  let mut keys := nodes
  for item in rest.take quorum do
    let mut found := false
    while !found do
      let key :: others := keys | return false
      keys := others
      found := (← signed key digest item)
  return true

def unavailable : String := "vault coin unavailable"

private def inconsistent : String := "unconfirmed vault evidence inconsistent"

private def point (row : Row) : Node.Backend.Point := (CoreTransaction.txidNumber row.coin.txid, row.coin.vout)

/-- `OPR-39` step 2: the change of the one transaction that spends exactly the roots that are gone.
    `roots` are the mature coins of the scan. -/
private def parent (vault : Sealed) (core : Core) (keep : Nat → ByteArray → Run ByteArray) (roots gone : List Row)
    (first : Row) : Run Coin := do
  let some (claimed, raw) ← spender core (point first) | throw unavailable
  let shape := "unsupported unconfirmed vault shape"
  let inputs := raw.tx.inputs.toList.map Node.Backend.point
  let known := Std.HashMap.ofList (roots.map fun row => (point row, row))
  let some spent := inputs.mapM (known.get? ·) | throw shape
  unless (Std.HashSet.ofList inputs).size == inputs.length do throw shape
  let [(change, vout)] := raw.tx.outputs.toList.zipIdx.filter (·.1.script == vault.script) | throw shape
  unless 0 < change.amount do throw shape
  let unproved := "unconfirmed vault authority not proved"
  unless raw.id == claimed && raw.tx.inputs.all (·.scriptSig.isEmpty) do throw unproved
  let user ← hexBytes vault.vault.template.userKey 33 "user key"
  let nodes ← vault.vault.template.nodeKeys.mapM (hexBytes · 33 "node key")
  let common := Sighash.prepare raw.tx
  for ((input, row), stack) in (raw.tx.inputs.toList.zip spent).zip raw.stacks.toList do
    unless ← normal vault user nodes (common.digest input vault.witness row.coin.amount) stack do throw unproved
  unless raw.stacks.size == spent.length do throw unproved
  -- The roots are distinct, so equal counts and one direction make the sets equal.
  unless inputs.length == gone.length && gone.all fun row => inputs.contains (point row) do throw unavailable
  return { txid := Node.BackendJson.le 32 raw.id, vout, amount := change.amount, parent := ← keep raw.id raw.bytes }

/-- `OPR-39`: the pending change, if any, once the evidence of every scanned coin holds. -/
private def resident (vault : Sealed) (core : Core) (keep : Nat → ByteArray → Run ByteArray)
    (tip : Node.Backend.Anchor) (rows gone : List Row) : Run (Option (Option Coin)) := do
  let (young, roots) := gone.partition (·.immature tip.height)
  let some first := roots.head? | if young.isEmpty then return some none else throw unavailable
  let change ← parent vault core keep (rows.filter (!·.immature tip.height)) roots first
  unless young.isEmpty do throw unavailable
  match ← core.seen tip (CoreTransaction.txidNumber change.txid, change.vout) with
  | .moved => return none
  | .absent => throw unavailable
  | .live output depth =>
    unless depth == 0 && output == ⟨change.amount, vault.script⟩ do throw inconsistent
    return some (some change)

/-- The planned pair as the user's signer takes it, with everything its reader is told. -/
structure Pair where
  primary : Packet
  escape : Packet
  texts : String × String
  preview : String
  charge : Nat

private def pays (vault : Sealed) (coins : List Coin) (outputs : List (ByteArray × Nat)) : Run Packet :=
  need (Packet.build (Psbt.spending coins Coordinator.escapeSequence outputs) coins vault.witness)
    "the planned transaction does not encode"

/-- The most inputs of a Spend by `OPR-83`'s count, by `OPR-35`'s size of either member and by `OPR-46`'s
    request with every user signature at its longest. No sum or script but these changes a size. -/
private def width (vault : Sealed) (destination escape : ByteArray) : Nat :=
  let blank := fun (inputs : Nat) (outputs : List ByteArray) => show Option Nat from do
    let coins := (List.range inputs).map fun vout => ({ txid := Node.BackendJson.le 32 1, vout, amount := 0 } : Coin)
    let tx := Psbt.spending coins Coordinator.escapeSequence (outputs.map (·, 0))
    let packet ← Packet.build tx coins vault.witness
    let zeros := fun (count : Nat) => (⟨Array.replicate count 0⟩ : ByteArray)
    let signed := { packet with inputs := packet.inputs.map fun (map : Psbt.Map) => map.push ⟨2, zeros 33, zeros 72⟩ }
    return (signed.encode.size + 2) / 3 * 4
  Compose.largest Compose.inputLimit fun inputs =>
    let shapes := [[destination, vault.script], [escape]]
    shapes.all (finalizedVsize (maximumWitness vault.vault.template) inputs · ≤ maximumVsize) &&
      match shapes.map (blank inputs) with
      | [some primary, some escape] => Coordinator.taken vault primary (some escape)
      | _ => false

/-- `OPR-85` item 17: the change of a vault payment with fewer than ten confirmations. -/
private def former (vault : Sealed) (tip : Nat) (row : Row) : Bool :=
  tip < row.coin.height + 9 && match Node.Backend.parseRaw row.coin.parent with
    | .ok raw =>
      let ours := raw.tx.outputs.toList.filter (·.script == vault.script)
      raw.stacks.all (·.getLast? == some vault.witness) && ours.length == 1 && 1 < raw.tx.outputs.size
    | .error _ => false

/-- The Spend from the final bracket. Its refusals say what the specification lists and name no coin. -/
def spend (vault : Sealed) (core : Core) (network : Node.Configuration.Network) (destination : ByteArray)
    (amount : Nat) (budget : Budget := {}) : Run Pair := do
  let escape ← scriptAt vault.vault.escapeDescriptor 0
  let (metered, meter) ← core.metered budget
  -- Whether a coin of the last bracket read null.
  let gone ← IO.mkRef false
  let kept ← IO.mkRef ({} : Std.HashMap Nat ByteArray)
  -- Coins of one transaction share its bytes, which are charged before they are kept.
  let keep := fun (id : Nat) (bytes : ByteArray) => do
    if let some bytes := (← kept.get).get? id then return bytes
    let parents := (← meter.spent.get).parents + bytes.size
    unless parents ≤ budget.parents do throw (exhausted "bytes of previous transactions" budget.parents)
    meter.spent.modify fun spent => { spent with parents }
    kept.modify (·.insert id bytes)
    return bytes
  let reading : Reading (Option Coin) := {
    fault := fun _ => inconsistent, moved := fun _ => "unconfirmed vault view changed", absent := some unavailable
    start := fun rows => do
      gone.set false
      kept.set {}
      unless rows ≤ budget.rows do throw (exhausted "inventory rows" budget.rows)
    keep := fun _ row bytes => keep (point row).1 bytes
    prove := fun tip rows absent => do
      unless absent.isEmpty do gone.set true
      resident vault metered keep tip rows absent }
  let composed : Run Pair := do
    let (accepted, pending) ← metered.accept vault.script reading network
    if accepted.rows.isEmpty then throw "the vault holds no confirmed coin"
    let (young, mature) := accepted.rows.partition (·.immature accepted.height)
    let spent := (pending.map (·.parent)).bind fun bytes => (Node.Backend.parseRaw bytes (keepStacks := false)).toOption
    let roots := (spent.map (·.tx.inputs.toList.map Node.Backend.point)).getD []
    let live := mature.filter fun row => !roots.contains (point row)
    let sum := fun (rows : List Row) => Compose.total (rows.map (·.coin))
    let terms : Terms := {
      vault := vault.vault, script := vault.script, destination, amount, escape, fees := ← fees core, pending
      width := width vault destination escape, coins := live.map (·.coin), young := sum young }
    let form := terms.form
    let pick ← match terms.choose form with
      | .ok pick => pure pick
      | .error reason =>
        let ripe := young.foldl (fun height row => max height (row.coin.height + 99)) 0
        throw (s!"{reason}. Immature coinbase value: {sum young} sat" ++
          if young.isEmpty then "" else s!", all mature at tip height {ripe}")
    let charge := amount + terms.payFee pick.count
    unless charge ≤ vault.vault.hotMaxPerTx do
      throw s!"Hot charge {charge} sat (output {amount} + fee {terms.payFee pick.count}) is above hot_max_per_tx {vault.vault.hotMaxPerTx}"
    -- Six copies of the pair live at once at most: packets, texts, the request file and the check of each.
    unless (← meter.spent.get).parents + 6 * (2 * pick.parents) ≤ budget.live do throw (exhausted "bytes of live memory" budget.live)
    let primary ← pays vault pick.coins [(destination, amount), (vault.script, terms.change pick)]
    let sweep ← pays vault pick.coins [(escape, terms.sweep form pick)]
    let texts := (primary.text, sweep.text)
    let group ← match validateRequest vault.vault (.spend texts.1 texts.2) with
      | .ok group => pure group
      | .error reason => throw s!"the planned pair is refused: {reason.code}: {reason.explanation}"
    let left := live.filter fun row => !pick.coins.any fun coin => coin.txid == row.coin.txid && coin.vout == row.coin.vout
    let escapeFee := terms.escapeFee form pick.count
    let facts : Notice.Facts := {
      reads := live.length + young.length + pending.toList.length, pending := pending.isSome
      left := (left.length, sum left), young := (young.length, sum young), form, escapeFee
      childFee := Compose.childFee terms.fees.rate (terms.size pick.count [escape]) escapeFee 1
      former := left.any (former vault accepted.height) }
    return { primary, escape := sweep, texts, preview := group.display ++ facts.text, charge }
  tryCatch composed fun reason => do
    throw (if (← gone.get) || reason == unavailable then reason ++ reconcile else reason)

/-- `OPR-37` and `OPR-42`: the script of an address, which must be one of the sealed Hot destinations at an
    index a guardian looks at. The network and the allowlist are bound before any chain read. -/
def destination (vault : Sealed) (address : String) : Run ByteArray := do
  let limit := vault.vault.maxDerivationIndex
  let .ok (_, hot) := destinationDescriptors vault.vault | throw "a sealed destination does not parse"
  -- An address in capitals is the same address where the encoding has one case.
  let lowered := if address == address.toUpper then address.toLower else address
  for descriptor in hot do
    for path in descriptor.paths do
      for index in [:if path.wildcard then limit + 1 else 1] do
        if let .ok (some script) := path.derive index then
          let shown := renderPayee vault.vault.network script
          if shown != hexEncode script && (shown == address || shown == lowered) then return script
  throw s!"--destination is no address of a sealed Hot destination on {vault.vault.network}, at the indexes 0 to {limit}"

/-- A folder that is not there yet. It is made only when there is something to write. -/
def newFolder (path : String) : Run Unit := do
  if (← (System.FilePath.symlinkMetadata path).toBaseIO) matches .ok _ then throw s!"{path} exists already: --out names a new folder"

private def makeFolder (path : String) : Run Unit := attempt (IO.FS.createDir path) s!"cannot make the new folder {path}"

private def review (file : String) : String :=
  s!"{file}: btc-policy-verify validate SEALED {file} displays it; read that before signing"

/-- `OPR-43`: compose, describe, flush the preview, and only then write. -/
def writeSpend (vault : Sealed) (core : Core) (network : Node.Configuration.Network) (destination : ByteArray)
    (amount : Nat) (out : String) : Run String := do
  let pair ← spend vault core network destination amount
  unless ← Coordinator.write? IO.getStdout pair.preview do throw "the preview could not be written: nothing was planned"
  makeFolder out
  for (name, text) in [("hot.psbt", pair.texts.1), ("escape.psbt", pair.texts.2)] do writeParts s!"{out}/{name}" [text, "\n"]
  Coordinator.writeRequest s!"{out}/request.json" vault "spend" [("spend", pair.texts.1), ("escape", pair.texts.2)]
  return "\n".intercalate [s!"hot.psbt {pair.primary.txid}", s!"escape.psbt {pair.escape.txid}", review "request.json",
    s!"hot_charge {pair.charge} of hot_max_per_tx {vault.vault.hotMaxPerTx}",
    s!"window {vault.vault.hotMaxPerWindow} sat per {vault.vault.hotWindowSecs} s on each guardian",
    "unsigned: the user key signs both before spend submit"]

/-- `SPN-44`. -/
def batchLimit : Nat := 24

/-- `OPR-65`: an age of the interval and of a margin of at most a day, by the coin's own block. An immature
    coinbase has no age that is enough. -/
def eligible (vault : LiveVault) (tip : Accepted) (row : Row) : Bool :=
  let interval := vault.refreshMinIntervalSecs
  !row.immature tip.height && row.time + interval + min 86400 interval ≤ tip.time

private def batches : Nat → List Row → List (List Row)
  | 0, _ | _, [] => []
  | fuel + 1, rows => rows.take batchLimit :: batches fuel (rows.drop batchLimit)

/-- The eligible coins, oldest first, in batches filled to the limit, and how many coins are held back. -/
def refresh (vault : Sealed) (core : Core) (network : Node.Configuration.Network) : Run (List (List Row) × Nat) := do
  let kept ← IO.mkRef 0
  let absent := "a confirmed coin of the vault is not unspent on this Bitcoin Core: nothing was planned" ++ reconcile
  let (accepted, _) ← core.accept vault.script {
    absent := some absent, start := fun _ => kept.set 0
    keep := fun tip row bytes => do
      unless eligible vault.vault tip row do return .empty
      let size := (← kept.get) + bytes.size
      unless size ≤ Compose.parentLimit do
        throw s!"the previous transactions of the eligible coins take more than {Compose.parentLimit} bytes"
      kept.set size
      return bytes
    prove := fun _ _ gone => if gone.isEmpty then return some () else throw absent : Reading Unit } network
  if accepted.rows.isEmpty then throw "the vault holds no confirmed coin"
  let (ready, held) := accepted.rows.partition (eligible vault.vault accepted)
  let aged := (ready.map fun row => ((row.time, point row), row)).mergeSort fun (a, _) (b, _) =>
    ((compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))).isLE
  return (batches aged.length (aged.map (·.2)), held.length)

/-- One batch: its coins into one vault output, at a fee that a guardian still takes (`SPN-47`). -/
def batch (vault : Sealed) (rate : Nat) (rows : List Row) : Run (Packet × String) := do
  let coins := canonical (rows.map (·.coin))
  let funds := Compose.total coins
  let size := finalizedVsize (maximumWitness vault.vault.template) coins.length [vault.script]
  let fee := min rate vault.vault.refreshMaxFeerate * size
  unless fee < funds do throw s!"a fee of {fee} sat takes the whole value"
  let packet ← pays vault coins [(vault.script, funds - fee)]
  let text := packet.text
  match validateRequest vault.vault (.refresh text) with
  | .ok _ => return (packet, text)
  | .error reason => throw s!"{reason.code}: {reason.explanation}"

/-- Writes one folder for each batch in sending order. A batch that no policy admits ends the plan: the ones
    before it stay, and no coin is left out of it. -/
def writeRefresh (vault : Sealed) (core : Core) (network : Node.Configuration.Network) (out : String) : Run String := do
  let (batches, held) ← refresh vault core network
  let count := batches.length
  if count == 0 then return s!"nothing is eligible for a refresh: {held} coin(s) held back"
  let rate := (← fees core).rate
  let mut lines := []
  for (rows, index) in batches.zipIdx do
    let name := s!"batch-{index + 1}"
    let made ← (batch vault rate rows).run.toBaseIO
    match made.toOption.getD (.error "the program could not make it") with
    | .error reason =>
      for line in lines do attempt (IO.println line) "the report could not be written"
      throw s!"{name} of {count} cannot be made, and none from it on was written: {reason}"
    | .ok (packet, text) =>
      if index == 0 then makeFolder out
      makeFolder s!"{out}/{name}"
      writeParts s!"{out}/{name}/refresh.psbt" [text, "\n"]
      Coordinator.writeRequest s!"{out}/{name}/request.json" vault "refresh" [("refresh", text)]
      lines := lines ++ [s!"{name}/refresh.psbt {packet.txid} {rows.length} input(s)"]
  return "\n".intercalate (lines ++ [s!"{held} coin(s) held back", review "request.json",
    "unsigned: the user key signs each before refresh submit, which takes them in this order"])

end Operator.Plan
