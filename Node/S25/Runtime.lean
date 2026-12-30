import Node.S25.Ingress
import Node.S25.Assembly
import Node.Drivers
import Node.S25.VaultCache

namespace Node.S25Runtime

open S25 Verifier Http BackendJson

/-- One signed revision-5 envelope to one peer, tried at each of its endpoints in turn.
    Each write starts only through the caller's fence, on a link of the node's poison
    guard. The fence checks the reservation under the worker's locks. Each link holds one
    guard slot for its exchange; a full guard table refuses the write with zero bytes.
    Each send is bounded by `per_send_deadline_secs` and the remaining relay window. -/
def relaySend (identity : Envelope.Identity) (key : Secret.Key) (clock : Clock.Source)
    (limits : Configuration.Channel) (peers : Option Health.Peers) (link : Linker) (peer : NodeId)
    (encoded : ByteArray) (deadline : Nat) (live : IO Bool) (fence : WriteFence)
    (poisoned : BaseIO Bool := pure false) :
    IO S25Ingress.Relayed := do
  let answered := fun reply => do
    if let some peers := peers then
      unless ← poisoned do peers.attempted peer reply
  let some member := identity.members.find? (·.peer.id == peer) | return .refused
  for endpoint in member.peer.endpoints do
    unless ← live do return .refused
    let wall ← clock.unix
    if deadline < wall then return .refused
    let sendMs := min (min limits.perSendDeadline (deadline - wall + 1) * 1000) (2^64 - 1)
    let some nonce ← Secret.randomBytes 16 | break
    let header : Envelope.Header :=
      ⟨5, identity.wallet, identity.manifest, identity.id, peer, nonce, wall⟩
    let some envelope ← Envelope.sign key header "request" encoded | break
    let reply ← Secret.withBytes envelope fun body =>
      (postChannel endpoint body limits.maxResponseBytes sendMs
        (fun status bytes => pure (Sender.Reply.classify status bytes)) (proof := identity.proof peer)
        fence (link := some link)).run
    -- The peer-delivery report hears only whether a started write was answered.
    match reply with
    | .error .cancelled => return .refused
    | .ok .transport | .error _ => answered false
    | .ok result =>
      answered true
      return match result with
      | .limited seconds => .busy seconds
      | .unknown => .unreachable
      | _ => .taken
  return .unreachable

/-- Each queued partial's place in the channel retry schedule, by queue entry. -/
abbrev PartialWaits := IO.Ref (List (Nat × S25Ingress.RelayPeer))

structure Runtime where
  shared : S25State.Shared
  service : S25Ingress.Service
  reads : S25Http.Reads
  client : Rpc.Client
  port : S25Assembly.Port
  identity : Envelope.Identity
  channelKey : Secret.Key
  limits : Configuration.Channel
  witness : Bytes
  partialWaits : PartialWaits
  peers : Option Health.Peers := none
  /-- The vault's confirmed coins. The drivers of `VaultCache` keep it and the release pass reads it. -/
  vault : VaultCache.Handle
  /-- Writes one line for the operator without waiting for a reader. -/
  notice : String → BaseIO Unit := fun _ => pure ()

/-- `WTC-10`'s keyed observations: every reply that an Escape's evidence uses, by its key. -/
structure Observed where
  tip : Backend.Anchor
  /-- Cached coins, vault outputs of the authorized transactions, and the target's inputs. -/
  live : List (Backend.Point × Option Backend.Output)
  /-- The inputs of the authorized ancestors, on the active chain alone. -/
  mined : List (Backend.Point × Option Backend.Output)
  /-- The target, and the ancestors that no input of the target names. -/
  named : List (Digest × Backend.Presence)
  deriving BEq

/-- Release evidence with the observations it rests on and the size of the accepted
    history it was read against (Escape only). -/
structure ReleaseView where
  chain : ChainView := {}
  seen : Option Observed := none
  authorizedCount : Option Nat := none

/-- Accepted history only grows, so an unchanged size means no transaction was
    authorized after the view counted the authorized mempool outputs. -/
def ReleaseView.valid (view : ReleaseView) (state : NodeState) : Bool :=
  view.authorizedCount.all (· == state.retainedHistory.accepted.length)

/-- `DUR-29`: the same evidence. The fee requirement is no part of it (`WTC-15`). -/
def ReleaseView.agrees (view pinned : ReleaseView) : Bool :=
  view.chain.fresh && view.seen == pinned.seen && view.chain == pinned.chain

private def pointOf (point : Outpoint) : Backend.Point := (point.txid, point.index)

/-- `WTC-24`'s most unconfirmed ancestors. -/
def ancestorLimit : Nat := 24

/-- `WTC-24`: every unconfirmed ancestor is an authorized transaction in the mempool, and each of its
    inputs is on the active chain or made by another of them. `parents` made an unconfirmed input of
    the target. -/
private def ancestryProved (seen : Observed) (ancestors : List CheckedTx) (parents : List Digest) : Bool :=
  let resident := (parents ++ (seen.named.filter (·.2 == .resident)).map (·.1)).eraseDups
  let chained := Std.HashSet.ofList ((seen.mined.filter (·.2.any (·.confirmed))).map (·.1))
  resident.length ≤ ancestorLimit && resident.all fun id =>
    (ancestors.find? (·.txid == id)).any fun tx => tx.inputs.all fun input =>
      chained.contains (pointOf input) || resident.contains input.txid

/-- `WTC-10`: confirmed vault coins still unspent, plus the vault outputs of authorized mempool
    transactions still unspent. Two equal collections of the named observations between two reads of
    the tip carry it, and nothing else that the mempool holds is read. Unconfirmed outside deposits
    are never counted. The confirmed coins come from the cache alone (`WTC-5`): when it is not at the
    tip, the read refuses and scans nothing. -/
private def Runtime.escapeView (rt : Runtime) (state : NodeState) (c : Candidate) : Call ReleaseView := do
  let accepted := state.retainedHistory.accepted
  let script := rt.vault.script.data.toList
  let ancestors := (state.lineage LineageBounds.normative c.checked).ancestors
  let parents := c.checked.inputs.map (·.txid)
  let ids := c.checked.txid :: (ancestors.map (·.txid)).filter (!parents.contains ·)
  let distinct := fun (points : List Outpoint) => (Std.HashSet.ofList (points.map pointOf)).toList
  let spent := distinct (ancestors.flatMap (·.inputs))
  let tip ← Backend.tip rt.client
  let some cache ← rt.vault.held | throw .stale
  unless cache.anchor == tip do throw .stale
  let confirmed := cache.coins.map fun coin =>
    (⟨⟨coin.point.1, coin.point.2⟩, coin.amount, script, rt.witness⟩ : InputFact)
  let cached := Std.HashSet.ofList (cache.coins.map (·.point))
  let made := accepted.flatMap fun tx => tx.tx.outputs.zipIdx.filterMap fun (out, index) =>
    if out.script == script && !cached.contains (tx.txid, index) then
      some (⟨⟨tx.txid, index⟩, out.amount, script, rt.witness⟩ : InputFact)
    else none
  let points := distinct ((confirmed ++ made ++ c.checked.inputFacts).map (·.point))
  let collect := return {
    tip, live := points.zip (← Backend.prevouts rt.client points)
    mined := spent.zip (← Backend.prevouts rt.client spent (mempool := false))
    named := ids.zip (← Backend.presence rt.client ids) : Observed }
  let seen ← S25Backend.bracket rt.client tip collect
  -- DUR-31: an Escape that the mempool or the chain already holds has nothing to release.
  unless seen.named.head?.any (·.2 == .absent) do return {}
  let live := Std.HashMap.ofList seen.live
  let unspent := fun (isConfirmed : Bool) (fact : InputFact) => (do
    let some output := (live.get? (pointOf fact.point)).join | return none
    -- The cache and the authorized bytes say what each one is.
    unless output.confirmed == isConfirmed && output.value.amount == fact.amount &&
        output.value.script == rt.vault.script do throw .stale
    return some fact : Except Failure (Option InputFact))
  let watched ← liftExcept do
    return ((← confirmed.mapM (unspent true)) ++ (← made.mapM (unspent false))).filterMap id
  -- An input's own reply says where the transaction that made it stands.
  let origins := c.checked.inputs.filterMap fun point =>
    (live.get? (pointOf point)).join.map fun output => (point.txid, output.confirmed)
  unless ancestryProved seen ancestors ((origins.filter (!·.2)).map (·.1)) do return {}
  let active := (ancestors.map (·.txid)).filter fun id =>
    (origins.lookup id).isSome || (seen.named.lookup id).any (· != .absent)
  let grounded := c.checked.inputFacts.all watched.contains
  return {
    seen, authorizedCount := some accepted.length
    chain := {
      stamp := tip.hash, fresh := true, watched, activeAuthorized := active
      packageChecked := true
      preWitness := if grounded then some ⟨c.gen, c.checked, tip.hash⟩ else none } }

/-- Evidence for a candidate's release. A failed or disagreeing read is retried once as a whole, and
    then it is no evidence. -/
def Runtime.view (rt : Runtime) (state : NodeState) (c : Candidate) : IO ReleaseView := do
  if c.role == .escape then
    if let .ok view ← (rt.escapeView state c).run then return view
    return (← (rt.escapeView state c).run).toOption.getD {}
  let once := S25Backend.preflight rt.client rt.witness (c.role == .refresh) [c.checked.inputs]
  let first ← once
  let base ← if first.fresh then pure first else once
  return { chain := { base with packageChecked := base.fresh } }

/-- `DUR-29`: the pinned evidence read again right before an authority step, or nothing if any of it
    changed. -/
private def Runtime.renew (rt : Runtime) (state : NodeState) (c : Candidate) (pinned : ReleaseView) :
    IO (Option ChainView) := do
  let fresh ← rt.view state c
  return if fresh.agrees pinned then some fresh.chain else none

/-- NCH-7 for one queued partial: one logical attempt over its recipient's endpoints in manifest
    order, each with its own reservation and a fresh envelope, each send bounded by
    `per_send_deadline_secs` and the time left. A reply ends the attempt; only a transport
    failure moves on to the next endpoint. -/
def deliverPartial (shared : S25State.Shared) (identity : Envelope.Identity) (key : Secret.Key)
    (limits : Configuration.Channel) (peers : Option Health.Peers) (worker : Locks.Section)
    (entry : QueueEntry) : IO S25Ingress.Relayed := do
  let some member := identity.members.find? (·.peer.id == entry.recipient) | return .refused
  let deadline := entry.row.originalDeadline
  for endpoint in member.peer.endpoints do
    let wall ← shared.clock.unix
    if deadline < wall then return .refused
    let heard ← IO.mkRef (none : Option Sender.Reply)
    let _ ← S25Partial.dispatchPartial shared worker entry.id identity key endpoint entry.recipient
      limits.maxResponseBytes (min limits.perSendDeadline (deadline - wall + 1))
      (heard := fun reply => do
        heard.set (some reply)
        if let some peers := peers then
          unless (← shared.latches).poisoned do
            peers.attempted entry.recipient (reply != .transport) (some deadline))
    -- No reply heard: the entry was not claimed, or poison cancelled the send.
    match ← heard.get with
    | some .transport => continue
    | some (.limited seconds) => return .busy seconds
    | some .unknown => return .unreachable
    | some _ => return .taken
    | none => return .refused
  return .unreachable

/-- NCH-8 over the partial queue, which the release driver polls. Each partial waits out its
    own retry interval, as a Carrier does, and a peer's later partials wait behind its first. -/
def dispatchPartials (shared : S25State.Shared) (identity : Envelope.Identity) (key : Secret.Key)
    (limits : Configuration.Channel) (peers : Option Health.Peers) (waits : PartialWaits)
    (worker : Locks.Section) (state : NodeState) : IO Unit := do
  let queue := state.effectJournal.queue
  waits.modify (·.filter fun (id, _) => queue.any (·.id == id))
  let mut held : List NodeId := []
  for entry in queue do
    if held.contains entry.recipient then continue
    let wait := (List.lookup entry.id (← waits.get)).getD { id := entry.recipient, due := 0 }
    if (← IO.monoMsNow) < wait.due then
      held := entry.recipient :: held
      continue
    let answer ← deliverPartial shared identity key limits peers worker entry
    let remaining := entry.row.originalDeadline - (← shared.clock.unix)
    let again := answer.retry wait (← IO.monoMsNow) remaining
    waits.modify fun rows => rows.filter (·.1 != entry.id) ++ again.toList.map (entry.id, ·)
    if again.isSome then held := entry.recipient :: held

private def Runtime.dispatch (rt : Runtime) (worker : Locks.Section) (state : NodeState) : IO Unit :=
  dispatchPartials rt.shared rt.identity rt.channelKey rt.limits rt.peers rt.partialWaits worker state

/-- SPN-33: a pending Hold or an ordinary candidate may be settled by a spender
    with no local proposal (a remote broadcast, a conflict, a retired proposal).
    Settle each checked mempool spender of their inputs; the watch settles
    confirmed ones. -/
private def Runtime.settleMempool (rt : Runtime) (worker : Locks.Section) : IO Unit := do
  let state ← rt.shared.snapshot worker
  let ordinary := state.candidates.filter (fun c => c.role != .escape && !c.terminal)
  let points := state.pendingLog.flatMap (·.inputs) ++ ordinary.flatMap (·.checked.inputs)
  let mut rest := (points.foldl (fun (seen : Std.HashSet (Nat × Nat)) p => seen.insert (p.txid, p.index)) {}).toList
  while !rest.isEmpty do
    let (chunk, tail) := rest.splitAt 256
    rest := tail
    let read : Call (ChainView × List VerifiedTx) := do
      let tip ← Backend.tip rt.client
      let ids ← Backend.spenders rt.client chunk
      let mut seen := []
      for id in (ids.filterMap id).eraseDups do
        -- Only a transaction still in the mempool; a confirmed one is the watch's.
        let some (raw, none) ← Backend.transaction rt.client id | continue
        let tx := CoreTransaction.unpack raw.tx
        if tx.inputs.any (fun input => chunk.contains (input.point.txid, input.point.index)) then
          seen := ⟨tx, tip.hash, true, false⟩ :: seen
      unless (← Backend.tip rt.client) == tip do throw .stale
      return ({ stamp := tip.hash, fresh := true }, seen.reverse)
    if let .ok (view, seen) ← read.run then
      for tx in seen do
        let _ ← rt.shared.observeSettlement worker view tx

/-- Assembles a quorum this node holds and hands it off. The dispatch and the backend can be slow, so
    each later step renews the view. -/
private def Runtime.deliver (rt : Runtime) (worker : Locks.Section) (port : S25Assembly.Port) (held : NodeState)
    (c : Candidate) (view : ReleaseView) : IO Unit := do
  let renew := rt.renew held c view
  if let some id ← S25Assembly.propose rt.shared worker port c.id view.chain view.valid renew then
    let _ ← S25Assembly.handoff rt.shared worker port id view.chain view.valid renew

/-- One release pass: authorize and queue this node's shares for each peer,
    dispatch the queue, assemble a quorum it holds, and settle what is present. An export asks
    the backend for its fee requirement, so every export comes after each candidate's own delivery. It
    comes before the settlement, whose reads would use up its window. -/
def Runtime.releasePass (rt : Runtime) (worker : Locks.Section) : IO Unit := do
  let (state, env) ← rt.shared.timedSnapshot worker
  if state.refusesSigning && !state.armed then return
  let cfg := rt.shared.config
  let exports ← IO.mkRef []
  for c in state.candidates do
    if c.terminal || !c.eligible cfg state env (checkHold := false) then continue
    let held ← rt.shared.snapshot worker
    let view ← rt.view held c
    unless view.chain.fresh do continue
    for member in cfg.policy.members do
      if member.node != cfg.member.node then
        let _ ← rt.shared.authorizePartial worker c.id (.publicTransport member.node) view.chain view.valid
    rt.dispatch worker (← rt.shared.snapshot worker)
    rt.deliver worker { rt.port with requirement := do
      exports.set (c :: (← exports.get))
      return none } held c view
  rt.dispatch worker (← rt.shared.snapshot worker)
  for c in (← exports.get).reverse do
    let held ← rt.shared.snapshot worker
    let view ← rt.view held c
    if view.chain.fresh then rt.deliver worker rt.port held c view
  rt.settleMempool worker

/-- The witness selector of the vault's recovery branch is empty. -/
def recoveryWitness (stack : List ByteArray) : Bool :=
  match stack.reverse with
  | _ :: selector :: _ => selector.isEmpty
  | _ => false

/-- `WTC-14`'s longest watch pass. -/
def watchLimit : Nat := 144

/-- `WTC-13`: how far below the tip the watch starts, at startup and after a reset. -/
def lookback : Nat := 144

/-- `WTC-13`: the newest block at most 100 replaced ones deep, so 101 anchors. -/
def anchorLimit : Nat := 101

/-- `WTC-13`'s cursor. The next height to scan is the one above the newest anchor. -/
structure Cursor where
  /-- The start height, fixed by the tip that the guardian read before it claimed its generation. -/
  start : Nat
  /-- The first height to scan while no anchor stands. -/
  low : Nat := start
  /-- The top of the scanned range, newest first, each block the parent of the one before it. -/
  anchors : List Backend.Anchor := []
  deriving BEq, Repr

def Cursor.create (tip : Backend.Anchor) : Cursor := { start := tip.height - lookback }

/-- `WTC-13`: drops every anchor that is proved off the active chain. When none is left, the watch
    starts again at the start height, or lower when the chain is now shorter. A failed read proves
    nothing and ends the pass. -/
private def Runtime.reconcile (rt : Runtime) (cursor : IO.Ref Cursor) : Call Cursor := do
  let held ← cursor.get
  let mut anchors := held.anchors
  repeat
    let some newest := anchors.head? | break
    if ← VaultWallet.active rt.client newest then break
    anchors := anchors.tail
  if anchors.length == held.anchors.length then return held
  let next := if anchors.isEmpty then { start := held.start } else { held with anchors }
  cursor.set next
  rt.notice <| match anchors.head? with
    | some newest => s!"WARNING: a reorganization replaced blocks the watch had scanned; it resumes above height {newest.height}"
    | none => s!"WARNING: a reorganization replaced every block the watch remembers; it starts again {lookback} blocks below the tip or lower"
  return next

/-- One watch pass over the active blocks after the cursor. Each spend of the vault script becomes
    a checked alert and a checked settlement, and the cursor moves only when the whole pass is
    proved. True when the pass ended below the tip it captured, so the next is due at once. -/
def Runtime.watchPass (rt : Runtime) (cursor : IO.Ref Cursor) (worker : Locks.Section)
    (halted : IO Bool := pure false) : IO Bool := do
  if let some peers := rt.peers then
    let wall ← rt.shared.clock.unix
    unless (← rt.shared.latches).poisoned do peers.expirePartials wall
  let read : Call (Backend.Anchor × List (VerifiedTx × Outpoint) × Cursor) := do
    let mut held ← rt.reconcile cursor
    let tip ← Backend.tip rt.client
    if held.anchors.isEmpty then
      held := { held with low := min held.low (tip.height - lookback) }
      cursor.set held
    let first := held.anchors.head?.elim held.low (·.height + 1)
    if tip.height + 1 < first then throw .stale
    -- WTC-12: the range's first block extends the newest anchor, or the active block below the range.
    let below ← match held.anchors.head? with
      | some newest => pure (some newest.hash)
      | none => if first == 0 then pure (some 0) else Backend.blockHash rt.client (first - 1)
    let some below := below | throw .stale
    let mut parent := below
    let mut found := []
    let mut anchors := held.anchors
    for height in [first:min tip.height (first + watchLimit - 1) + 1] do
      if ← halted then throw .cancelled
      let some id ← Backend.blockHash rt.client height | throw .stale
      let data ← Backend.block rt.client ⟨height, id⟩
      -- WTC-12: each scanned block extends the last one.
      unless data.block.prev == parent do throw .stale
      for entry in data.entries do
        let tx := CoreTransaction.unpack entry.raw.tx
        for spent in entry.spends do
          if spent.value.script == rt.vault.script then
            found := (⟨tx, tip.hash, true, recoveryWitness spent.witness⟩, ⟨spent.prev.1, spent.prev.2⟩) :: found
      parent := id
      anchors := ⟨height, id⟩ :: anchors
    let some last := anchors.head? | throw .stale
    -- WTC-14: a fork that was active only during the scan ends in another block, or has left the
    -- chain once the tip is confirmed. A block on top is the next pass's range.
    if last.height == tip.height && last != tip then throw .stale
    unless ← VaultWallet.active rt.client tip do throw .stale
    unless ← VaultWallet.active rt.client last do throw .stale
    return (tip, found.reverse, { held with anchors := anchors.take anchorLimit })
  let .ok (tip, found, next) ← read.run | return false
  let view : ChainView := { stamp := tip.hash, fresh := true }
  for (tx, point) in found do
    let _ ← rt.shared.recordAlert worker view tx point rt.vault.script.data.toList
    let _ ← rt.shared.observeSettlement worker view tx
  cursor.set next
  let _ ← rt.shared.prunePass worker view
  return next.anchors.head?.any (·.height < tip.height)

structure Running where
  stop : IO.Promise Unit
  /-- The same stop for the deadline thread, which reads no promise. -/
  stopped : IO.Ref Bool
  deadlineTid : UInt64
  jobs : List Drivers.Job

private def schedule (rt : Runtime) (stop : IO.Promise Unit) (kind : Drivers.Kind)
    (pass : Locks.Section → IO Unit) : IO Drivers.Job := do
  let halted := do return (← rt.shared.latches).poisoned
  IO.asTask do
    Drivers.loop kind rt.shared.clock (Drivers.waitFor rt.shared.clock stop halted) do
      let job ← Locks.spawn fun worker => try pass worker catch _ => pure ()
      let _ ← IO.wait job

/-- The dedicated deadline thread first, then the release and watch passes. The watch takes its start
    height from the tip given here. -/
def start (rt : Runtime) (tip : Backend.Anchor) : IO Running := do
  let stop ← IO.Promise.new
  let stopped ← IO.mkRef false
  try
    let halted := do return (← rt.shared.latches).poisoned
    let (tid, deadline) ← rt.shared.startDeadline
      (Drivers.waitDeadline rt.shared.clock do return (← stopped.get) || (← halted))
    let cursor ← IO.mkRef (Cursor.create tip)
    let release ← schedule rt stop .release rt.releasePass
    let ending := do return (← stop.isResolved) || (← halted)
    let watch ← schedule rt stop .watch fun worker => do
      while (← rt.watchPass cursor worker ending) && !(← ending) do pure ()
    for job in [deadline, release, watch] do
      if ← IO.hasFinished job then throw (IO.userError "driver exited at startup")
    -- These two only talk to the backend, where an operation can take hours, so stop does not
    -- join them: they give up a long operation at its next progress read.
    for driver in [rt.vault.run, rt.vault.runWallet] do
      discard <| IO.asTask (prio := .dedicated) (driver stop)
    return ⟨stop, stopped, tid, [deadline, release, watch]⟩
  catch e =>
    stopped.modify fun _ => true
    stop.resolve ()
    throw e

def Running.finish (running : Running) : IO Unit := do
  running.stopped.modify fun _ => true
  running.stop.resolve ()
  for job in running.jobs do
    let _ ← IO.wait job

end Node.S25Runtime
