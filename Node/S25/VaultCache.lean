import Node.S25.VaultWallet
import Std.Sync.Mutex

/-! The vault-unspent cache (`WTC-5`, `WTC-6`, `WTC-9`): the vault's confirmed coins at one block,
    and the two background drivers that keep it.

    The refresher alone writes the cache and the sync report. Each pass takes the first source that
    serves: the wallet, else a walk from the cached block, which first undoes up to 100 replaced
    ones, else a cold scan. The scan runs in a job of its own for as long as it advances, and the
    walk is tried again on every pass meanwhile. The wallet driver creates, imports and repairs the wallet from a finished scan.
    The release driver only reads the cache, and nothing here reads a PIN, an arm state or a node
    lock.

    A cell that several threads use is written with `modify` alone: the runtime loses a plain `set`
    that meets another thread's `get`. -/

namespace Node.VaultCache

open Http Rpc Supervisor

/-- `WTC-6`'s longest walk. -/
def deltaWindow : Nat := 32

/-- `WTC-6`: the most replaced blocks that are undone before a cold scan is due. -/
def undoLimit : Nat := 100

/-- What the refresher last observed (`API-19`). -/
structure Sync where
  cached : Bool := false
  /-- The cache is at the tip the last successful check saw. -/
  current : Bool := false
  scan : Option Phase := none

inductive State where
  | ready | stalled | scanning | catchingUp | neverSynced
  deriving BEq

/-- `API-19`: the first that applies. -/
def Sync.state (sync : Sync) : State :=
  if sync.current then .ready else
  match sync.scan with
  | some (.stalled _) | some .retrying => .stalled
  | some _ => .scanning
  | none => if sync.cached then .catchingUp else .neverSynced

def State.text : State → String
  | .ready => "ready"
  | .stalled => "stalled"
  | .scanning => "scanning"
  | .catchingUp => "catching_up"
  | .neverSynced => "never_synced"

/-- The percentage of this node's own scan, while it is what the state reports. -/
def Sync.percent (sync : Sync) : Option Nat :=
  if sync.current then none else
  match sync.scan with
  | some (.running percent) | some (.stalled percent) => percent
  | _ => none

/-- What the refresher and the wallet driver tell each other. -/
structure Flow where
  /-- `WTC-9`: a repair is due, and no wallet read replaces the cache. -/
  latched : Bool := false
  /-- From the latch until its scan is published, nothing else moves the cache. -/
  replace : Bool := false
  /-- The wallet driver has no active import plan and needs a new scan. -/
  wanted : Bool := false
  /-- The wallet's first build waits for a scan that the cache needs. -/
  waits : Bool := false
  /-- The finished scan the wallet work starts from. -/
  seed : Option Inventory := none
  /-- The wallet is complete, with its history proved through this block. -/
  proved : Option Backend.Anchor := none

structure Job where
  result : Task (Except IO.Error (Except Failure Inventory))
  done : Task Unit

structure Handle where
  private mk ::
  client : Client
  script : ByteArray
  wallet : VaultWallet.Handle
  private cache : IO.Ref (Option Inventory)
  private sync : IO.Ref Sync
  private flow : IO.Ref Flow
  private job : IO.Ref (Option Job)
  /-- A finished scan whose block was replaced, until a cache is published or it proves of no use. -/
  private replaced : IO.Ref (Option Inventory)
  /-- Publishes `vault_wallet_serving`. -/
  private serving : Bool → BaseIO Unit
  private notice : String → BaseIO Unit
  /-- Set when the refresher ends, so that no operation outlives it by more than its next wait. -/
  private ended : IO.Ref Bool
  private poisoned : IO Bool

def create (client : Client) (wallet : VaultWallet.Handle) (serving : Bool → BaseIO Unit := fun _ => pure ())
    (notice : String → BaseIO Unit := fun _ => pure ()) (poisoned : IO Bool := pure false) : BaseIO Handle :=
  return ⟨client, wallet.script, wallet, ← IO.mkRef none, ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef none,
    ← IO.mkRef none, serving, notice, ← IO.mkRef false, poisoned⟩

private def Handle.halted (h : Handle) : IO Bool := return (← h.ended.get) || (← h.poisoned)

/-- Lines for the error stream, written in order by a thread of their own: a reader that stopped
    reading holds up no driver. -/
def notices : BaseIO (String → BaseIO Unit) := do
  let last ← Std.Mutex.new (Task.pure ())
  return fun line => last.atomically do
    set (← BaseIO.mapTask (prio := .dedicated) (fun _ => discard (IO.eprintln line).toBaseIO) (← get))

/-- The published cache. Whoever uses it checks its block against the tip (`WTC-5`). -/
def Handle.held (h : Handle) : BaseIO (Option Inventory) := h.cache.get

/-- The published report. It takes no lock and makes no backend call. -/
def Handle.report (h : Handle) : BaseIO Sync := h.sync.get

def Handle.state (h : Handle) : BaseIO Flow := h.flow.get

private def Handle.publish (h : Handle) (next : Inventory) (scanned := false) : BaseIO Unit := do
  -- The wallet driver can set the latch while a walk is under way.
  if !scanned && (← h.flow.get).replace then return
  h.cache.modify fun _ => some next
  h.replaced.modify fun _ => none
  h.sync.modify ({ · with cached := true })

/-- `WTC-6`: the inventory at the nearest active block on its anchor's own branch. Each block above
    that one is read by its hash and undone, its last transaction first: what it created goes, and
    what it spent comes back as the block's own prevouts give it. The caller must still prove the
    result on the active chain. -/
def disconnect (c : Client) (script : ByteArray) (from_ : Inventory) : Call Inventory := do
  let mut coins := from_.coins
  let mut last := from_.anchor
  for undone in [:undoLimit + 1] do
    if ← VaultWallet.active c last then return ⟨last, coins⟩
    if undone == undoLimit || last.height == 0 then break
    let data ← Backend.block c last
    for entry in data.entries.reverse do
      if entry.raw.tx.outputs.any (·.script == script) then
        coins := coins.filter (·.point.1 != entry.raw.id)
      for spend in entry.spends do
        if spend.value.script == script then coins := ⟨spend.prev, spend.value.amount, spend.height⟩ :: coins
    last := ⟨last.height - 1, data.block.prev⟩
  throw .stale

/-- `WTC-12`: the replaced blocks undone, then every block above through the lesser of the tip and
    the window, each linked to the one before it, the last still active at the end. Anything less is
    discarded whole. -/
def walk (c : Client) (script : ByteArray) (from_ : Inventory) (tip : Backend.Anchor) : Call Inventory := do
  let base ← disconnect c script from_
  let stop := min tip.height (base.anchor.height + deltaWindow)
  let mut coins := base.coins
  let mut last := base.anchor
  for height in [last.height + 1:stop + 1] do
    let some id ← Backend.blockHash c height | throw .stale
    let data ← Backend.block c ⟨height, id⟩
    unless data.block.prev == last.hash do throw .stale
    for entry in data.entries do
      let spent := entry.spends.filterMap fun spend => if spend.value.script == script then some spend.prev else none
      unless spent.isEmpty do coins := coins.filter fun coin => !spent.contains coin.point
      for (output, index) in entry.raw.tx.outputs.toList.zipIdx do
        if output.script == script then coins := coins ++ [⟨(entry.raw.id, index), output.amount, height⟩]
    last := ⟨height, id⟩
  unless ← VaultWallet.active c last do throw .stale
  return ⟨last, coins⟩

private def Handle.startScan (h : Handle) : IO Unit := do
  if (← h.job.get).isSome then return
  h.sync.modify ({ · with scan := some (.running none) })
  let report := fun phase => do
    let before := (← h.sync.get).scan
    h.sync.modify ({ · with scan := some phase })
    if phase matches .stalled _ then
      unless before matches some (.stalled _) do
        h.notice "WARNING: the vault scan has stopped advancing; the guardian keeps waiting for it"
  -- The reply grows with the coins, and dust must not cheaply cost the vault its Escape.
  let result ← IO.asTask (prio := .dedicated)
    (Supervisor.scan h.client h.script report h.halted (limit := 2 * replyLimit)).run
  h.job.modify fun _ => some ⟨result, result.map (fun _ => ()) (sync := true)⟩

/-- Whether the cache already stands at or past the scan's block on the same active chain. -/
private def Handle.further (h : Handle) (found : Inventory) : Call Bool := do
  if (← h.flow.get).replace then return false
  let some held ← h.cache.get | return false
  if held.anchor.height < found.anchor.height then return false
  VaultWallet.active h.client held.anchor

/-- A finished scan is published at its own block while that block is active. Only proof that it
    left the active chain discards it: a check with no answer is repeated on the next pass. -/
private def Handle.settle (h : Handle) : IO Unit := do
  let some job ← h.job.get | return
  unless ← IO.hasFinished job.result do return
  let clear := do
    h.job.modify fun _ => none
    h.sync.modify ({ · with scan := none })
  match ← IO.wait job.result with
  | .ok (.ok found) =>
    let check : Call (Bool × Bool) := return (← VaultWallet.active h.client found.anchor, ← h.further found)
    match ← check.run with
    | .error _ => return
    | .ok (false, _) =>
      -- `WTC-6`: it can still move the cache. It is no scan for the wallet work, and none for a repair.
      unless (← h.flow.get).replace do h.replaced.modify fun _ => some found
      clear
    | .ok (true, further) =>
      unless further do h.publish found (scanned := true)
      -- The wallet work starts only after the publication.
      h.flow.modify ({ · with seed := some found, replace := false, wanted := false, waits := false })
      clear
  | _ => clear

private def Handle.readWallet (h : Handle) (tip : Backend.Anchor) : IO (Option Inventory) := do
  let flow ← h.flow.get
  let some proved := flow.proved | return none
  let down := do
    h.flow.modify ({ · with proved := none })
    h.serving false
    return none
  match ← (VaultWallet.read h.client h.wallet proved tip).run with
  | .ok (.ok coins) =>
    h.serving true
    return some ⟨tip, coins⟩
  | .ok (.error .unseated) =>
    h.flow.modify ({ · with latched := true, replace := true, seed := none })
    down
  | .ok (.error .locked) =>
    h.serving false
    return none
  -- A moved tip says nothing about the wallet, and an unconfirmed spend of a coin leaves it in use.
  | .error .stale => return none
  | _ => down

/-- `WTC-6`: moves the cache from a scan whose block was replaced. Proof that this cannot be done drops
    the scan. After a read with no answer, or any other error, the next pass tries again. -/
private def Handle.recover (h : Handle) (tip : Backend.Anchor) : IO Unit := do
  let some found ← h.replaced.get | return
  let next : Call (Option Inventory) := do
    let next ← walk h.client h.script found tip
    return if ← h.further next then none else some next
  match ← next.run with
  | .ok (some next) => h.publish next
  | .ok none | .error .stale | .error .malformed | .error (.rpc (-5)) => h.replaced.modify fun _ => none
  | .error _ => return

/-- One pass: a finished scan first, then sources in `WTC-6`'s order until the cache is at the tip
    or only the cold scan is left. -/
def Handle.refresh (h : Handle) : IO Unit := do
  h.settle
  repeat
    if ← h.halted then return
    let tip ← match ← (Backend.tip h.client).run with
      | .ok tip => pure tip
      | .error _ =>
        h.sync.modify ({ · with current := false })
        h.serving false
        if (← h.cache.get).isNone then h.startScan
        return
    let atTip := do
      let held ← h.cache.get
      h.sync.modify ({ · with current := held.any (·.anchor == tip) })
    atTip
    if !(← h.flow.get).replace then
      if let some next ← h.readWallet tip then h.publish next
    if (← h.flow.get).replace then
      h.startScan
      return
    let some held ← h.cache.get
      | h.recover tip
        if (← h.cache.get).isSome then continue
        h.startScan
        return
    if held.anchor == tip then
      h.replaced.modify fun _ => none
      atTip
      if (← h.flow.get).wanted then h.startScan
      return
    match ← (walk h.client h.script held tip).run with
    | .ok next =>
      -- The tip moved below the cache and back while it was read.
      if next.anchor == held.anchor then return
      h.publish next
    | .error _ =>
      -- A replaced scan is only for a cache that cannot walk: its repair can take 132 block reads.
      h.recover tip
      if (← h.cache.get).any (·.anchor != held.anchor) then continue
      h.startScan
      return

/-- What the guardian says of its own Automatic Escape. It names chain readiness alone. -/
def Sync.notice (sync : Sync) : String :=
  match sync.state, sync.cached with
  | .ready, _ => "Automatic Escape: the vault's coins are known at the chain tip"
  | _, false => "WARNING: Automatic Escape is unavailable: the first scan of the vault's coins has not finished"
  | _, true => "WARNING: Automatic Escape is unavailable: the vault's coins are behind the chain tip"

/-- The cold scan under way. -/
def Handle.running (h : Handle) : IO (List (Task Unit)) := do
  let some job ← h.job.get | return []
  return if ← IO.hasFinished job.done then [] else [job.done]

/-- The refresher, first pass immediate. A finished scan wakes it early. -/
def Handle.run (h : Handle) (stop : IO.Promise Unit) : IO Unit := do
  let stopped := stop.result?.map (fun _ => ()) (sync := true)
  let mut said := ({} : Sync).notice
  h.notice said
  repeat
    if (← stop.isResolved) || (← h.halted) then
      h.ended.modify fun _ => true
      return
    try h.refresh catch _ => h.sync.modify ({ · with current := false })
    let now := (← h.sync.get).notice
    if now != said then
      said := now
      h.notice said
    h.client.wait (stopped :: (← h.running)) h.client.limits.refresh

/-- One attempt at the wallet work when it is due. False when there is nothing to do now. -/
def Handle.tendWallet (h : Handle) (worker : VaultWallet.Worker) : IO Bool := do
  let flow ← h.flow.get
  if flow.proved.isSome || ((flow.latched || flow.wanted || flow.waits) && flow.seed.isNone) then return false
  let used := flow.seed.map (·.anchor)
  match ← (worker.advance flow.seed).run with
  | .ok (.ready proved) =>
    worker.pace.set {}
    h.flow.modify ({ · with latched := false, wanted := false, seed := none, proved := some proved })
  | .ok .unseated => h.flow.modify ({ · with latched := true, replace := true, seed := none })
  | .ok .needsScan =>
    -- A scan published meanwhile may already carry the plan.
    h.flow.modify fun flow =>
      if flow.seed.map (·.anchor) == used then { flow with wanted := true, seed := none } else flow
  | .ok .unseeded => h.flow.modify fun flow => { flow with waits := flow.seed.isNone }
  | .error _ => pause h.client worker.pace
  return true

/-- The wallet driver. Its work may take hours, so nothing waits for it. -/
def Handle.runWallet (h : Handle) (stop : IO.Promise Unit) : IO Unit := do
  let stopped := stop.result?.map (fun _ => ()) (sync := true)
  let told ← IO.mkRef false
  let report := fun phase => do
    let stalled := phase matches .stalled _
    if stalled && !(← told.get) then
      h.notice "WARNING: the vault wallet's history scan has stopped advancing; the guardian keeps waiting for it"
    told.set stalled
  let worker : VaultWallet.Worker := ⟨h.client, h.wallet, ← IO.mkRef {}, h.halted, report⟩
  repeat
    if (← stop.isResolved) || (← h.halted) then return
    let busy ← try h.tendWallet worker catch _ => do
      pause h.client worker.pace
      pure true
    unless busy do h.client.wait [stopped] h.client.limits.retry

end Node.VaultCache
