import Node.S25.Ingress
import Node.S25.Assembly
import Node.Drivers
import Node.S25.VaultWallet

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
  let some member := identity.members.find? (·.peer.id == peer) | return .taken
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

/-- Core's relay floors in BTC/kvB, as integer sat/vB rounded up. -/
def standaloneRate (client : Rpc.Client) : Call Nat := do
  let info ← Rpc.call client "getmempoolinfo"
  let pool ← liftExcept (field info "mempoolminfee" >>= amount)
  let relay ← liftExcept (field info "minrelaytxfee" >>= amount)
  return (max pool relay + 999) / 1000

/-- Confirmed candidates from the UTXO set at one tip. The set ignores the
    mempool, so `unspentCoins` rechecks them. -/
private def scannedCoins (client : Rpc.Client) (script : ByteArray) (witness : Bytes) (stamp : Nat) :
    Call (List InputFact) := do
  let reply ← Rpc.call client "scantxoutset" s!"\"start\",[\"raw({hexEncode script})\"]"
  unless ← liftExcept (field reply "success" >>= bool) do throw .stale
  unless (← liftExcept (field reply "bestblock" >>= hash)) == stamp do throw .stale
  let rows ← liftExcept (field reply "unspents" >>= array)
  rows.mapM fun row => liftExcept do
    let point : Outpoint := ⟨← field row "txid" >>= hash, ← field row "vout" >>= nat⟩
    return ⟨point, ← field row "amount" >>= amount, script.data.toList, witness⟩

/-- The candidates still unspent including the mempool, each confirmed or not as
    expected. A spent one is dropped; a changed one makes the read stale. -/
private def unspentCoins (client : Rpc.Client) (candidates : List (InputFact × Bool)) :
    Call (List InputFact) := do
  let mut rest := candidates
  let mut kept := []
  while !rest.isEmpty do
    let (chunk, tail) := rest.splitAt 256
    rest := tail
    let replies ← Backend.prevouts client (chunk.map fun (fact, _) => (fact.point.txid, fact.point.index))
    unless replies.length == chunk.length do throw .malformed
    for (fact, confirmed) in chunk, reply in replies do
      let some output := reply | continue
      unless output.confirmed == confirmed && output.value.amount == fact.amount &&
          output.value.script.data.toList == fact.script do throw .stale
      kept := fact :: kept
  return kept.reverse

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
  vaultScript : ByteArray
  witness : Bytes
  partialWaits : PartialWaits
  peers : Option Health.Peers := none
  /-- The watch-only descriptor wallet that serves the vault cache when it is ready (`WTC-6`). -/
  wallet : Option VaultWallet.Handle := none

/-- Release evidence with the mempool sequence and the size of the accepted
    history it was read against (Escape only). -/
structure ReleaseView where
  chain : ChainView := {}
  poolSequence : Option Nat := none
  authorizedCount : Option Nat := none

/-- Accepted history only grows, so an unchanged size means no transaction was
    authorized after the view counted the authorized mempool outputs. -/
def ReleaseView.valid (view : ReleaseView) (state : NodeState) : Bool :=
  view.authorizedCount.all (· == state.retainedHistory.accepted.length)

/-- Takes the wallet out of use until its retry time; the cold scan serves meanwhile. -/
private def Runtime.walletDown (rt : Runtime) (wallet : VaultWallet.Handle)
    (observed : VaultWallet.Phase) : IO Unit := do
  let retryAt := (← IO.monoMsNow) / 1000 + VaultWallet.retrySecs
  wallet.phase.atomically do
    unless (← get) == observed do return
    set (VaultWallet.Phase.failed retryAt)
    rt.shared.setWalletServing false

/-- `WTC-6`: the confirmed candidates at `tip`, from the wallet while it is ready. A moved tip
    makes the whole read stale; any other wallet failure takes the wallet out of use and the
    cold scan answers this read. -/
private def Runtime.confirmedCoins (rt : Runtime) (tip : Backend.Anchor) : Call (List InputFact) := do
  if let some wallet := rt.wallet then
    let phase ← wallet.phase.atomically get
    if let .ready _ := phase then
      let read : Call (Except Failure (List InputFact)) := do
        try return .ok (← VaultWallet.read rt.client wallet tip) catch failure => return .error failure
      match ← read with
      | .ok coins => if (← wallet.phase.atomically get) == phase then return coins
      | .error .stale => throw .stale
      | .error _ => rt.walletDown wallet phase
  scannedCoins rt.client rt.vaultScript rt.witness tip.hash

/-- The wallet's own driver, outside the node's locks: it builds the wallet when it is out of use
    and its retry time has come, and reads it on every pass, so `vault_wallet_serving` is true
    only while a read through the wallet succeeds. A moved tip changes nothing until the next pass. -/
def Runtime.walletPass (rt : Runtime) (wallet : VaultWallet.Handle) : IO Unit := do
  let phase ← wallet.phase.atomically get
  if let .failed retryAt := phase then
    if (← IO.monoMsNow) / 1000 < retryAt then return
  let attempt : Call Unit := do
    unless phase matches .ready _ do VaultWallet.build rt.client wallet
    discard <| VaultWallet.read rt.client wallet (← Backend.tip rt.client)
  match ← attempt.run with
  | .ok () =>
    -- A routine read cannot undo a concurrent failure reported by the release driver.
    unless phase matches .ready _ do
      let since ← IO.monoMsNow
      wallet.phase.atomically do
        unless (← get) == phase do return
        set (VaultWallet.Phase.ready since)
        rt.shared.setWalletServing true
  | .error .stale => pure ()
  | .error _ => rt.walletDown wallet phase

/-- WTC-10: confirmed vault coins still unspent, plus the vault outputs of
    authorized mempool transactions still unspent, on one tip and one mempool
    sequence. Unconfirmed outside deposits are never counted. -/
private def Runtime.escapeView (rt : Runtime) (state : NodeState) (c : Candidate) : Call ReleaseView := do
  let tip ← Backend.tip rt.client
  let pool ← Backend.pool rt.client
  let resident : Std.HashSet Nat := Std.HashSet.ofList pool.ids
  let confirmed ← rt.confirmedCoins tip
  let script := rt.vaultScript.data.toList
  let unconfirmed := state.retainedHistory.accepted.flatMap fun tx =>
    if !resident.contains tx.txid then [] else
      tx.tx.outputs.zipIdx.filterMap fun (out, index) =>
        if out.script == script then some (⟨⟨tx.txid, index⟩, out.amount, script, rt.witness⟩ : InputFact)
        else none
  let watched ← unspentCoins rt.client (confirmed.map (·, true) ++ unconfirmed.eraseDups.map (·, false))
  let ancestors := (state.lineage LineageBounds.normative c.checked).ancestors
  let activeAuthorized ← (ancestors.map (·.txid)).filterM fun id =>
    if resident.contains id then pure true else Backend.confirmed rt.client id
  let rate ← standaloneRate rt.client
  unless (← Backend.tip rt.client) == tip && (← Backend.pool rt.client).seq == pool.seq do throw .stale
  let grounded := c.checked.inputFacts.all watched.contains
  return {
    poolSequence := some pool.seq, authorizedCount := some state.retainedHistory.accepted.length
    chain := {
      stamp := tip.hash, fresh := true, watched, activeAuthorized, standaloneRate := some rate
      packageChecked := true
      preWitness := if grounded then some ⟨c.gen, c.checked, tip.hash⟩ else none } }

/-- Evidence for a candidate's release. A failed read is no evidence; a stale
    Escape read is retried once as a whole. -/
def Runtime.view (rt : Runtime) (state : NodeState) (c : Candidate) : IO ReleaseView := do
  if c.role != .escape then
    let base ← S25Backend.preflight rt.client rt.witness (c.role == .refresh) [c.checked.inputs]
    return { chain := { base with packageChecked := base.fresh } }
  match ← (rt.escapeView state c).run with
  | .ok view => return view
  | .error .stale => return (← (rt.escapeView state c).run).toOption.getD {}
  | .error _ => return {}

/-- The tip and mempool sequence an Escape view was read on are still current. -/
private def Runtime.current (rt : Runtime) (view : ReleaseView) : IO Bool := do
  let some sequence := view.poolSequence | return true
  let read : Call Bool := do
    let tip ← Backend.tip rt.client
    return (← Backend.pool rt.client).seq == sequence && tip.hash == view.chain.stamp
  return (← read.run).toOption.getD false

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

/-- One release pass: authorize and queue this node's shares for each peer,
    dispatch the queue, assemble a quorum it holds, and settle what is present. -/
def Runtime.releasePass (rt : Runtime) (worker : Locks.Section) : IO Unit := do
  let (state, env) ← rt.shared.timedSnapshot worker
  if state.refusesSigning && !state.armed then return
  let cfg := rt.shared.config
  for c in state.candidates do
    if c.terminal || !c.eligible cfg state env (checkHold := false) then continue
    let view ← rt.view (← rt.shared.snapshot worker) c
    unless view.chain.fresh do continue
    for member in cfg.policy.members do
      if member.node != cfg.member.node then
        let _ ← rt.shared.authorizePartial worker c.id (.publicTransport member.node) view.chain view.valid
    rt.dispatch worker (← rt.shared.snapshot worker)
    if let some id ← S25Assembly.propose rt.shared worker rt.port c.id view.chain view.valid then
      let _ ← S25Assembly.handoff rt.shared worker rt.port id view.chain view.valid (rt.current view)
  rt.dispatch worker (← rt.shared.snapshot worker)
  rt.settleMempool worker

/-- The witness selector of the vault's recovery branch is empty. -/
def recoveryWitness (stack : List ByteArray) : Bool :=
  match stack.reverse with
  | _ :: selector :: _ => selector.isEmpty
  | _ => false

/-- Scan active blocks after the cursor for spends of the vault script, then
    record each as a checked alert and a checked settlement. -/
def Runtime.watchPass (rt : Runtime) (cursor : IO.Ref Backend.Anchor) (worker : Locks.Section) : IO Unit := do
  if let some peers := rt.peers then
    let wall ← rt.shared.clock.unix
    unless (← rt.shared.latches).poisoned do peers.expirePartials wall
  let read : Call (Backend.Anchor × List (VerifiedTx × Outpoint) × Backend.Anchor) := do
    let tip ← Backend.tip rt.client
    let mut from_ ← cursor.get
    -- Walk a reorganized cursor back along its own parents to the active chain,
    -- at most 100 blocks, so every active block above the fork gets scanned.
    for _ in [:100] do
      if from_.height == 0 || (← Backend.blockHash rt.client from_.height) == some from_.hash then break
      let some parent ← Backend.parent rt.client from_ | throw .stale
      from_ := parent
    let mut found := []
    let mut last := from_
    for height in [from_.height + 1:min (tip.height + 1) (from_.height + 51)] do
      let some id ← Backend.blockHash rt.client height | throw .stale
      let data ← Backend.block rt.client ⟨height, id⟩
      -- WTC-12: each scanned block extends the last one.
      unless data.block.prev == last.hash do throw .stale
      for entry in data.entries do
        let tx := CoreTransaction.unpack entry.raw.tx
        for spent in entry.spends do
          if spent.value.script == rt.vaultScript then
            found := (⟨tx, tip.hash, true, recoveryWitness spent.witness⟩, ⟨spent.prev.1, spent.prev.2⟩) :: found
      last := ⟨height, id⟩
    unless (← Backend.tip rt.client) == tip do throw .stale
    return (tip, found.reverse, last)
  let .ok (tip, found, last) ← read.run | return
  let view : ChainView := { stamp := tip.hash, fresh := true }
  for (tx, point) in found do
    let _ ← rt.shared.recordAlert worker view tx point rt.vaultScript.data.toList
    let _ ← rt.shared.observeSettlement worker view tx
  cursor.set last
  let _ ← rt.shared.prunePass worker view

structure Running where
  stop : IO.Promise Unit
  deadlineTid : UInt64
  jobs : List Drivers.Job

private def schedule (rt : Runtime) (stop : IO.Promise Unit) (kind : Drivers.Kind)
    (pass : Locks.Section → IO Unit) : IO Drivers.Job := do
  let halted := do return (← rt.shared.latches).poisoned
  IO.asTask do
    Drivers.loop kind rt.shared.clock (Drivers.waitFor rt.shared.clock kind stop halted) do
      let job ← Locks.spawn fun worker => try pass worker catch _ => pure ()
      let _ ← IO.wait job

/-- The dedicated deadline thread first, then the release and watch passes. -/
def start (rt : Runtime) (cursor : Backend.Anchor) : IO Running := do
  let stop ← IO.Promise.new
  try
    let halted := do return (← rt.shared.latches).poisoned
    let (tid, deadline) ← rt.shared.startDeadline (Drivers.waitFor rt.shared.clock .deadline stop halted)
    let cursor ← IO.mkRef cursor
    let release ← schedule rt stop .release rt.releasePass
    let watch ← schedule rt stop .watch (rt.watchPass cursor)
    for job in [deadline, release, watch] do
      if ← IO.hasFinished job then throw (IO.userError "driver exited at startup")
    -- A wallet build may rescan for minutes, so this driver is not joined at stop: it ends
    -- after its current pass.
    if let some wallet := rt.wallet then
      discard <| IO.asTask do
        Drivers.loop .watch rt.shared.clock (Drivers.waitFor rt.shared.clock .watch stop halted) do
          try rt.walletPass wallet catch _ => pure ()
    return ⟨stop, tid, [deadline, release, watch]⟩
  catch e =>
    stop.resolve ()
    throw e

def Running.finish (running : Running) : IO Unit := do
  running.stop.resolve ()
  for job in running.jobs do
    let _ ← IO.wait job

end Node.S25Runtime
