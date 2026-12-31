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
    let floor := max pool (← field row "incrementalrelayfee" >>= amount)
    let whole := fun (rate : Nat) => (rate + 999) / 1000
    return { rate := whole (max (estimate.getD 0) floor), alone := whole (max pool (← field row "minrelaytxfee" >>= amount))
             floor := whole floor, estimated := estimate.any (floor ≤ ·) }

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
  /-- The inventory that it was composed from. -/
  tip : Accepted

/-- `signers` is the user key, for a vault with a wallet policy file (`OPR-94`). -/
private def pays (vault : Sealed) (signers : Psbt.Signers) (coins : List Coin) (outputs : List (ByteArray × Nat)) : Run Packet :=
  need (Packet.build (Psbt.spending coins Coordinator.escapeSequence outputs) coins vault.witness signers (labels := true))
    "the planned transaction does not encode"

/-- The most inputs of a Spend by `OPR-83`'s count, by `OPR-35`'s size of either member and by `OPR-46`'s
    request with every user signature at its longest, which has no derivation field. No sum or script but these changes a size. -/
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
  let signers ← vault.userSigners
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
    let (form, pick) ← match terms.choose with
      | .ok chosen => pure chosen
      | .error reason =>
        let ripe := young.foldl (fun height row => max height (row.coin.height + 99)) 0
        throw (s!"{reason}. Immature coinbase value: {sum young} sat" ++
          if young.isEmpty then "" else s!", all mature at tip height {ripe}")
    let charge := amount + terms.payFee pick.count
    unless charge ≤ vault.vault.hotMaxPerTx do
      throw s!"Hot charge {charge} sat (output {amount} + fee {terms.payFee pick.count}) is above hot_max_per_tx {vault.vault.hotMaxPerTx}"
    -- Six copies of the pair live at once at most: packets, texts, the request file and the check of each.
    unless (← meter.spent.get).parents + 6 * (2 * pick.parents) ≤ budget.live do throw (exhausted "bytes of live memory" budget.live)
    let primary ← pays vault signers pick.coins [(destination, amount), (vault.script, terms.change pick)]
    let sweep ← pays vault signers pick.coins [(escape, terms.sweep form pick)]
    let texts := (primary.text, sweep.text)
    let group ← match validateRequest vault.vault (.spend texts.1 texts.2) with
      | .ok group => pure group
      | .error reason => throw s!"the planned pair is refused: {reason.code}: {reason.explanation}"
    let left := live.filter fun row => !pick.coins.any fun coin => coin.txid == row.coin.txid && coin.vout == row.coin.vout
    let escapeFee := terms.escapeFee form pick.count
    let facts : Notice.Facts := {
      reads := live.length + young.length + pending.toList.length, pending := pending.isSome
      left := (left.length, sum left), young := (young.length, sum young), form, escapeFee
      -- The notice names a child of one P2WPKH input. `escape-wallet serve` measures the one it signs.
      childFee := Compose.childFee terms.fees.rate (terms.size pick.count [escape]) escapeFee 122
      former := left.any (former vault accepted.height) }
    return { primary, escape := sweep, texts, preview := group.display ++ facts.text, charge, tip := accepted }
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

/-- A folder that is not there yet and that this program can make. It is made for good only when there is
    something to write, so a scan of hours does not end at a folder that nobody can make. -/
def newFolder (path : String) (option := "--out") : Run Unit := do
  if (← (System.FilePath.symlinkMetadata path).toBaseIO) matches .ok _ then throw s!"{path} exists already: {option} names a new folder"
  attempt (IO.FS.createDir path) s!"cannot make the new folder {path}"
  attempt (IO.FS.removeDir path) s!"cannot make the new folder {path}"

/-- What a command made so far, the newest first. -/
private abbrev Made := IO.Ref (List String)

/-- Runs a writer of new files. One that fails takes away what it made, and nothing else. -/
private def undoing (use : Made → Run α) : Run α := do
  let made ← IO.mkRef []
  tryCatch (use made) fun reason => do
    for path in ← made.get do
      unless (← (IO.FS.removeFile path).toBaseIO) matches .ok _ do discard (IO.FS.removeDir path).toBaseIO
    throw reason

private def Made.folder (made : Made) (path : String) : Run Unit := do
  attempt (IO.FS.createDir path) s!"cannot make the new folder {path}"
  made.modify (path :: ·)

/-- A file in a folder of this run. Half of it can be there when the write fails. -/
private def Made.file (made : Made) (path : String) (write : System.FilePath → Run Unit) : Run Unit := do
  made.modify (path :: ·)
  write path

private def review (file : String) : String :=
  s!"{file}: btc-policy-verify validate SEALED {file} displays it; read that before signing"

/-- The three files of a pair in a new folder, or none. -/
def Pair.write (pair : Pair) (vault : Sealed) (out : String) : Run Unit :=
  undoing fun made => do
    made.folder out
    for (name, text) in [("hot.psbt", pair.texts.1), ("escape.psbt", pair.texts.2)] do
      made.file s!"{out}/{name}" (writeParts · [text, "\n"])
    made.file s!"{out}/request.json" (Coordinator.writeRequest · vault "spend" [("spend", pair.texts.1), ("escape", pair.texts.2)])

/-- `OPR-43`: compose, describe, flush the preview, and only then write. -/
def writeSpend (vault : Sealed) (core : Core) (network : Node.Configuration.Network) (destination : ByteArray)
    (amount : Nat) (out : String) : Run String := do
  let pair ← spend vault core network destination amount
  unless ← Coordinator.write? IO.getStdout pair.preview do throw "the preview could not be written: nothing was planned"
  pair.write vault out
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
def refresh (vault : Sealed) (core : Core) (network : Node.Configuration.Network) :
    Run (Accepted × List (List Row) × Nat) := do
  let absent := "a confirmed coin of the vault is not unspent on this Bitcoin Core: nothing was planned" ++ reconcile
  let (accepted, _) ← core.accept vault.script {
    absent := some absent
    prove := fun _ _ gone => if gone.isEmpty then return some () else throw absent : Reading Unit } network
  if accepted.rows.isEmpty then throw "the vault holds no confirmed coin"
  let (ready, held) := accepted.rows.partition (eligible vault.vault accepted)
  let aged := (ready.map fun row => ((row.time, point row), row)).mergeSort fun (a, _) (b, _) =>
    ((compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))).isLE
  return (accepted, batches aged.length (aged.map (·.2)), held.length)

/-- One batch before its transactions are read. -/
structure Batch where
  name : String
  rows : List Row
  funds : Nat
  rate : Nat
  fee : Nat

/-- A batch at a fee that a guardian still takes (`SPN-47`). -/
def Batch.priced (vault : Sealed) (rate : Nat) (rows : List Row) (index : Nat) : Batch :=
  let rate := min rate vault.vault.refreshMaxFeerate
  { name := s!"batch-{index + 1}", rows, funds := Compose.total (rows.map (·.coin)), rate
    fee := rate * finalizedVsize (maximumWitness vault.vault.template) rows.length [vault.script] }

/-- `OPR-65`: why no guardian could release a batch, which is then set aside whole. -/
def Batch.aside (vault : Sealed) (batch : Batch) : Option String :=
  if 10 * batch.fee > batch.funds then some s!"its fee of {batch.fee} sat is above a tenth of it"
  else if Compose.paysDust vault.script (batch.funds - batch.fee) then some "its one output is below the dust threshold"
  else none

/-- Writes one folder for each batch in sending order: its coins into one vault output. A batch that no guardian
    could release is reported and set aside, and changes no other. -/
def writeRefresh (vault : Sealed) (core : Core) (network : Node.Configuration.Network) (out : String) : Run String := do
  let signers ← vault.userSigners
  let (accepted, batches, held) ← refresh vault core network
  if batches.isEmpty then return s!"nothing is eligible for a refresh: {held} coin(s) held back"
  let fees ← fees core
  let batches := batches.zipIdx.map fun (rows, index) => Batch.priced vault fees.rate rows index
  let mut aside := []
  for batch in batches do
    if let some reason := batch.aside vault then
      let span := lockSecs vault.lock
      let first := batch.rows.foldl (fun first row => min first row.since) accepted.time
      aside := aside ++ [s!"{batch.name} set aside: {batch.rows.length} coin(s), {batch.funds} sat, earliest maturity at " ++
        s!"median time past {first + span}: {reason}"]
      -- `OPR-63`'s second threshold.
      if 5 * span ≤ 6 * (accepted.time - first) then
        Coordinator.warn (s!"{batch.name} holds a coin past 5/6 of its Recovery timelock, and this plan does not move it. " ++
          "Refresh again when the fee rate is lower, or spend the coin")
  let written := batches.filter fun batch => (batch.aside vault).isNone
  let rest := aside ++ [s!"{held} coin(s) held back"]
  if written.isEmpty then
    unless ← Coordinator.write? IO.getStdout ("\n".intercalate rest ++ "\n") do throw "the report could not be written"
    throw "every batch was set aside: nothing was written"
  let size := (written.map fun batch => (batch.rows.map (·.size)).sum).sum
  unless size ≤ Compose.parentLimit do
    throw s!"the previous transactions of the coins to refresh take {size} bytes, more than {Compose.parentLimit}"
  if vault.vault.refreshMaxFeerate < fees.floor then
    Coordinator.warn (s!"refresh_max_feerate {vault.vault.refreshMaxFeerate} sat/vB is below this Bitcoin Core's floor of {fees.floor} " ++
      "sat/vB: this backend may take no batch of the plan until the floor falls")
  -- Every read comes before the first file, so a lost backend or an interrupt there leaves nothing behind.
  let parented ← written.mapM fun batch => return (batch, canonical (← core.parented batch.rows))
  undoing fun made => do
    made.folder out
    let mut lines := []
    for (batch, coins) in parented do
      let { name, rows, funds, rate, fee } := batch
      let packet ← pays vault signers coins [(vault.script, funds - fee)]
      let text := packet.text
      if let .error reason := validateRequest vault.vault (.refresh text) then
        throw s!"{name} is refused: {reason.code}: {reason.explanation}"
      made.folder s!"{out}/{name}"
      made.file s!"{out}/{name}/refresh.psbt" (writeParts · [text, "\n"])
      made.file s!"{out}/{name}/request.json" (Coordinator.writeRequest · vault "refresh" [("refresh", text)])
      lines := lines ++ [s!"{name}/refresh.psbt {packet.txid} {rows.length} input(s), fee {fee} sat at {rate} sat/vB"]
    return "\n".intercalate (lines ++ rest ++ [review "request.json",
      "unsigned: the user key signs each before refresh submit, which takes them in this order"])

end Operator.Plan
