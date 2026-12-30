import Node.S25.Config
import Node.S25.Clock
import Node.Drivers
import Node.Locks
import Node.Lifecycle
import Node.Budget

namespace Node.S25State

structure Shared where
  private mk ::
  private gates : Locks.Gates
  private state : IO.Ref S25.NodeState
  /-- The alert queue behind its own lock, republished by every state write, so that `/events`
      never waits on the sign lock (`API-18`). -/
  private alertQueue : Std.Mutex (List S25.AlertEntry × Nat)
  private owners : Std.Mutex (Nat × List S25.SpendToken)
  private pinBudget : IO.Ref Budget.State
  private channelCharges : IO.Ref (List (S25.NodeId × List Nat))
  private dispatchingPartials : IO.Ref (List Nat)
  private handingOff : IO.Ref (List Nat)
  clock : Clock.Source
  config : S25.Config
  serving : Bool
  generationClaimed : Bool
  tls : Option Http.Tls := none
  book : Share.Book := {}

private def Shared.guard (shared : Shared) : Poison.State := shared.gates.guard

/-- Fresh process state. The retained lifecycle contributes only its latch and
    its persistence action. -/
def create (config : S25.Config) (clock : Clock.Source) (persist : BaseIO Bool)
    (locked := false) (serving := true) (generationClaimed := false) (tls : Option Http.Tls := none)
    (book : Share.Book := {}) : BaseIO Shared := do
  let gates ← Locks.Gates.create (← Poison.create locked false persist)
  let initial := S25Config.initial config
  return ⟨gates, ← IO.mkRef initial, ← Std.Mutex.new (initial.alerts, initial.alertCursor), ← Std.Mutex.new (0, []), ← IO.mkRef {}, ← IO.mkRef [], ← IO.mkRef [], ← IO.mkRef [],
    clock, config, serving, generationClaimed, tls, book⟩

def start (config : S25.Config) (clock : Clock.Source) (lifecycle : Lifecycle.Loaded)
    (tls : Option Http.Tls := none) (book : Share.Book := {}) : IO Shared := do
  unless ← lifecycle.generationClaimed do throw (IO.userError "generation claim required")
  create config clock lifecycle.persistLatch lifecycle.locked true true tls book

def Shared.latches (shared : Shared) : BaseIO Poison.Snapshot := shared.guard.snapshot

def Shared.poisonLatch (shared : Shared) : BaseIO Unit := shared.guard.latchPoison

/-- Every S25 outbound write goes through this guard's links, over TLS off loopback. -/
def Shared.link (shared : Shared) : Http.Linker := shared.guard.linker shared.tls shared.book

def Shared.setWalletServing (shared : Shared) (serving : Bool) : BaseIO Unit :=
  shared.guard.walletServing serving

/-- All store writers hold sign before store. The ticker only needs sign.
    Latches always come from the independent atomic publication. -/
private def Shared.withStore (shared : Shared) (worker : Locks.Section)
    (run : S25.NodeState → IO α) : IO α :=
  shared.gates.critical worker .sign shared.clock (retiring := true) do
    shared.gates.critical worker .store shared.clock (retiring := true) do
      run ((← shared.latches).applyTo (← shared.state.get))

/-- Every state write, under the sign and store locks. The alert queue is republished under its
    own lock, which is held only for this copy. -/
private def Shared.write (shared : Shared) (state : S25.NodeState) : BaseIO Unit := do
  shared.state.set state
  shared.alertQueue.atomically do set (state.alerts, state.alertCursor)

/-- The retained alerts and the cursor, from the alert queue's own lock alone. -/
def Shared.alerts (shared : Shared) : BaseIO (List S25.AlertEntry × Nat) :=
  shared.alertQueue.atomically get

def Shared.snapshot (shared : Shared) (worker : Locks.Section) : IO S25.NodeState :=
  shared.withStore worker pure

def Shared.timedSnapshot (shared : Shared) (worker : Locks.Section) : IO (S25.NodeState × S25.StepEnv) :=
  shared.withStore worker fun state => do
    return (state, ← S25Clock.sample shared.clock state S25Clock.noInput)

def deadlineDue (state : S25.NodeState) (raw : S25Clock.RawWall) : Bool :=
  state.cutoff (S25Clock.nowEff raw state.coordHighWater).seconds

def publishTick (guard : Poison.State) (state : S25.NodeState) (raw : S25Clock.RawWall) :
    BaseIO Poison.Publication :=
  guard.publishDeadline (deadlineDue state raw) raw.seconds

def publishThenPersist [Monad m] (publish : m Poison.Publication)
    (persist : Poison.Publication → m Unit) : m Unit := do
  persist (← publish)

def Shared.deadlineTick (shared : Shared) (worker : Locks.Section) : IO Unit :=
  publishThenPersist
    (shared.gates.critical worker .sign shared.clock (retiring := true) do
      publishTick shared.guard (← shared.state.get) (← S25Clock.rawWall shared.clock))
    (fun publication => shared.guard.persistPublication publication)

/-- Immediate first tick, then absolute one-second monotonic targets on a
    dedicated thread. The wait function handles shutdown and sleeping. -/
def Shared.startDeadline (shared : Shared) (waitUntil : Nat → IO Bool) : IO (UInt64 × Drivers.Job) := do
  let started ← IO.Promise.new
  let job ← Locks.spawn fun worker =>
    Drivers.loop .deadline shared.clock (fun due => do
      if (← shared.latches).poisoned then return false
      waitUntil due) do
        shared.deadlineTick worker
        -- Only once: a resolve takes the runtime's task lock, which nothing may hold up here.
        unless ← started.isResolved do started.resolve worker.tid
  let some tid ← IO.waitAny [started.result?, job.map (fun _ => none) (sync := true)]
    | throw (IO.userError "S25 deadline driver failed to start")
  return (tid, job)

def pruneStep (config : S25.Config) (state : S25.NodeState) (env : S25.StepEnv) : S25.StepResult :=
  S25.Node.step config state env .prunePass

def alertStep (config : S25.Config) (state : S25.NodeState) (env : S25.StepEnv)
    (observed : S25.VerifiedTx) (point : S25.Outpoint) (script : S25.Bytes) : S25.StepResult :=
  S25.Node.step config state env (.recordAlert observed point script)

private def Shared.update (shared : Shared) (worker : Locks.Section) (preflight : S25.ChainView)
    (step : S25.NodeState → S25.StepEnv → S25.StepResult) : IO S25.PublicObs :=
  shared.withStore worker fun state => do
    let env ← S25Clock.sample shared.clock state { S25Clock.noInput with preflight }
    let result := step state env
    shared.write result.state
    return result.obs

def Shared.prunePass (shared : Shared) (worker : Locks.Section)
    (preflight : S25.ChainView := {}) : IO S25.PublicObs :=
  shared.update worker preflight (pruneStep shared.config)

def Shared.recordAlert (shared : Shared) (worker : Locks.Section) (preflight : S25.ChainView)
    (observed : S25.VerifiedTx) (point : S25.Outpoint) (script : S25.Bytes) : IO S25.PublicObs :=
  shared.update worker preflight fun state env => alertStep shared.config state env observed point script

def permitLimit (config : S25.Config) (surface : S25.Surface) : Nat :=
  surface.permitLimit config.limits.channelPermits

def freePermit (config : S25.Config) (owners : List S25.SpendToken) (surface : S25.Surface) : Option Nat :=
  (List.range (min (permitLimit config surface) (owners.length + 1))).find? fun permit =>
    !owners.any (fun owner => owner.surface == surface && owner.permit == permit)

structure Owner where
  private mk ::
  private shared : Shared
  worker : Locks.Section
  token : S25.SpendToken

def Owner.transactWith (owner : Owner) (step : S25.NodeState → IO (α × S25.StepResult)) :
    IO (α × S25.StepResult) :=
  owner.shared.withStore owner.worker fun state => do
    let (value, result) ← step state
    owner.shared.write result.state
    return (value, result)

def Owner.transactIO (owner : Owner)
    (step : S25.NodeState → S25.StepEnv → IO S25.StepResult) : IO S25.StepResult :=
  Prod.snd <$> owner.transactWith fun state => do
    let result ← step state (← S25Clock.sample owner.shared.clock state S25Clock.noInput)
    return ((), result)

def Owner.transact (owner : Owner)
    (step : S25.NodeState → S25.StepEnv → S25.StepResult) : IO S25.StepResult :=
  owner.transactIO fun state env => pure (step state env)

def Shared.finish (shared : Shared) (worker : Locks.Section) (step : S25.NodeState → S25.StepResult) : IO Unit :=
  shared.withStore worker fun state => shared.write (step state).state

def Owner.finalize (owner : Owner) (step : S25.NodeState → S25.StepResult) : IO Unit :=
  owner.shared.finish owner.worker step

def Shared.writeFence (shared : Shared) (worker : Locks.Section)
    (validate : S25.NodeState → S25.StepEnv → Bool × Option S25.NodeState) : Http.WriteFence := fun write => do
  let started ← shared.withStore worker fun state =>
    (do
      let env ← S25Clock.sample shared.clock state S25Clock.noInput
      let (valid, refused) := validate state env
      if let some next := refused then shared.write next
      Locks.gatedWrite (m := IO) shared.latches valid write).toBaseIO
  IO.ofExcept started

def relayLive (row : S25.RelayReservation) (state : S25.NodeState) (env : S25.StepEnv) : Bool :=
  let within := match row.request with
    | .spend req =>
      env.nowEff < row.deadline && state.nonceLog.any (fun n =>
        n.key == req.auth.nonce && n.expiry == row.deadline && n.monoDeadline.any (env.nowMono < ·))
    | .refresh _ => env.nowEff ≤ row.deadline
  !state.poisoned && !state.effectJournal.integrityFault && within &&
    state.effectJournal.relays.contains row

def Shared.relayAvailable (shared : Shared) (worker : Locks.Section) (row : S25.RelayReservation) : IO Bool := do
  if (← shared.latches).poisoned then return false
  let (state, env) ← shared.timedSnapshot worker
  return relayLive row state env

def markRelayedStep (config : S25.Config) (row : S25.RelayReservation) (state : S25.NodeState) : S25.StepResult :=
  S25.Node.stepMarkRelayed config state S25Clock.noInput row

/-- The write that starts marks the Carrier relayed in the same critical section, so a
    peer that answers it finds an intent that counts holders (NCH-29). -/
def Shared.relayWriteFence (shared : Shared) (worker : Locks.Section) (row : S25.RelayReservation) :
    Http.WriteFence := fun write => do
  let started ← shared.withStore worker fun state =>
    (do
      let env ← S25Clock.sample shared.clock state S25Clock.noInput
      let submitted ← Locks.gatedWrite (m := IO) shared.latches (relayLive row state env) write
      if submitted.isSome then shared.write (markRelayedStep shared.config row state).state
      return submitted).toBaseIO
  IO.ofExcept started

def authorizeStep (config : S25.Config) (member : S25.Digest) (mode : S25.PartialMode)
    (state : S25.NodeState) (env : S25.StepEnv) : S25.StepResult :=
  S25.Node.step config state env (.authorizePartial member mode)

def Shared.authorizePartial (shared : Shared) (worker : Locks.Section) (member : S25.Digest)
    (mode : S25.PartialMode) (view : S25.ChainView)
    (valid : S25.NodeState → Bool := fun _ => true) : IO S25.PublicObs :=
  shared.withStore worker fun state => do
    let view := { view with fresh := view.fresh && valid state }
    let env ← S25Clock.sample shared.clock state { S25Clock.noInput with preflight := view }
    let result := authorizeStep shared.config member mode state env
    let latches ← shared.latches
    let result := if latches.poisoned then authorizeStep shared.config member mode (latches.applyTo state) env
      else result
    shared.write result.state
    return result.obs

def dispatchStep (config : S25.Config) (id : Nat) (state : S25.NodeState) (env : S25.StepEnv) :
    S25.StepResult :=
  S25.Node.step config state env (.dispatchPartial id)

def partialWriteCheck (config : S25.Config) (entry : S25.QueueEntry) (state : S25.NodeState)
    (env : S25.StepEnv) : Bool × Option S25.NodeState :=
  if state.effectJournal.queue.find? (·.id == entry.id) = some entry then
    let result := dispatchStep config entry.id state { env with transport := .retry }
    if result.effects.isEmpty then (false, some result.state) else (true, none)
  else (false, none)

def Shared.partialWriteFence (shared : Shared) (worker : Locks.Section) (entry : S25.QueueEntry) :
    Http.WriteFence :=
  shared.writeFence worker (partialWriteCheck shared.config entry)

def Shared.dispatchPartial (shared : Shared) (worker : Locks.Section) (id : Nat)
    (send : S25.QueueEntry → Http.WriteFence → IO S25.Delivery) : IO (Option S25.Delivery) := do
  let claim : Except IO.Error (Option S25.QueueEntry) ← shared.withStore worker fun state =>
    (do
      if (← shared.dispatchingPartials.get).contains id then return none
      let env ← S25Clock.sample shared.clock state { S25Clock.noInput with transport := .retry }
      let result := dispatchStep shared.config id state env
      if result.effects.isEmpty then
        shared.write result.state
        return none
      let entry := state.effectJournal.queue.find? (fun row => S25.QueueEntry.id row == id)
      if entry.isSome then shared.dispatchingPartials.modify (id :: ·)
      return entry).toBaseIO
  let claimed ← IO.ofExcept claim
  let some entry := claimed | return none
  let attempted ← IO.mkRef false
  let outcome ← IO.mkRef S25.Delivery.retry
  try
    let delivery ← send entry fun write =>
      shared.partialWriteFence worker entry do
        if ← attempted.get then return none
        let submitted ← write
        if submitted.isSome then attempted.set true
        return submitted
    outcome.set delivery
    return if ← attempted.get then some delivery else none
  finally
    shared.withStore worker fun state => do
      if ← attempted.get then
        shared.write (state.recordPartialDispatch entry (← outcome.get))
      shared.dispatchingPartials.modify (·.filter (· != id))

def proposeStep (config : S25.Config) (member : S25.Digest) (state : S25.NodeState) (env : S25.StepEnv) :
    S25.StepResult :=
  S25.Node.step config state env (.proposeAssemble member)

def handoffStep (config : S25.Config) (id : Nat) (state : S25.NodeState) (env : S25.StepEnv) :
    S25.StepResult :=
  S25.Node.step config state env (.handoffEffect id)

def settleStep (config : S25.Config) (tx : S25.VerifiedTx) (state : S25.NodeState) (env : S25.StepEnv) :
    S25.StepResult :=
  S25.Node.step config state env (.observeSettlement tx)

/-- The new proposal's effect id, read in the same critical section as the step. -/
def Shared.proposeAssemble (shared : Shared) (worker : Locks.Section) (member : S25.Digest)
    (view : S25.ChainView) (valid : S25.NodeState → Bool := fun _ => true) : IO (Option Nat) :=
  shared.withStore worker fun state => do
    unless valid state do return none
    let env ← S25Clock.sample shared.clock state { S25Clock.noInput with preflight := view }
    let result := proposeStep shared.config member state env
    shared.write result.state
    return if result.obs.body == .reply .ok then some result.state.effectJournal.cursor else none

def Shared.observeSettlement (shared : Shared) (worker : Locks.Section) (view : S25.ChainView)
    (tx : S25.VerifiedTx) : IO S25.PublicObs :=
  shared.update worker view (settleStep shared.config tx)

/-- The exact handoff of `kind`, with the backend answer still unknown. -/
def handoffCheck (config : S25.Config) (id : Nat) (view : S25.ChainView) (kind : S25.Handoff)
    (state : S25.NodeState) (env : S25.StepEnv) : Option (S25.NodeState × S25.Finalized) :=
  let result := handoffStep config id state { env with preflight := { view with result := .unknown } }
  match result.effects with
  | [.handoff found tx .unknown] => if found = kind then some (result.state, tx) else none
  | _ => none

/-- Rechecks the proposal under the store locks and commits its handoff only
    when the guard-linked write starts. A stale proposal starts nothing and
    changes nothing. -/
def Shared.handoffFence (shared : Shared) (worker : Locks.Section) (id : Nat) (view : S25.ChainView)
    (kind : S25.Handoff) (started : IO.Ref Bool)
    (valid : S25.NodeState → Bool := fun _ => true) : Http.WriteFence := fun write => do
  let attempt ← shared.withStore worker fun state =>
    (do
      unless valid state do return none
      let env ← S25Clock.sample shared.clock state S25Clock.noInput
      let checked := handoffCheck shared.config id view kind state env
      if ← started.get then return none
      let submitted ← Locks.gatedWrite (m := IO) shared.latches checked.isSome write
      if let (some (next, _), some _) := (checked, submitted) then
        shared.write next
        started.set true
      return submitted).toBaseIO
  IO.ofExcept attempt

/-- One attempt at an irreversible handoff. `deliver` gets the exact finalized
    transaction and may write it only through the fence. The answer is recorded
    apart from the handoff, and only when the write started. -/
def Shared.handoffEffect (shared : Shared) (worker : Locks.Section) (id : Nat) (view : S25.ChainView)
    (deliver : S25.Handoff → S25.Finalized → Http.WriteFence → IO S25.BackendResult)
    (valid : S25.NodeState → Bool := fun _ => true) :
    IO (Option S25.BackendResult) := do
  let claim : Except IO.Error (Option (S25.Handoff × S25.Finalized)) ← shared.withStore worker fun state =>
    (do
      if !valid state || (← shared.handingOff.get).contains id then return none
      let env ← S25Clock.sample shared.clock state S25Clock.noInput
      let result := handoffStep shared.config id state { env with preflight := { view with result := .unknown } }
      let some (.handoff kind tx _) := result.effects.head? | return none
      shared.handingOff.modify (id :: ·)
      return some (kind, tx)).toBaseIO
  let some (kind, tx) ← IO.ofExcept claim | return none
  let started ← IO.mkRef false
  let answer ← IO.mkRef S25.BackendResult.unknown
  try
    let result ← deliver kind tx (shared.handoffFence worker id view kind started valid)
    answer.set result
    unless ← started.get do return none
    return some result
  finally
    shared.withStore worker fun state => do
      if ← started.get then
        shared.write (state.recordBackendResult id (← answer.get))
      shared.handingOff.modify (·.filter (· != id))

def Owner.chargePin (owner : Owner) (config : Budget.Config) (pin : S25.PinVerdict) (expiry : Nat)
    (bindIntent : S25.NodeState → S25.NodeState) : IO (Option (S25.StepEnv × Option Budget.Charge)) :=
  owner.shared.withStore owner.worker fun state => do
    if state.refusesSigning then return none
    let env ← S25Clock.sample owner.shared.clock state S25Clock.noInput
    let verdict := match pin with
      | .normal => Budget.Verdict.normal
      | .duress => Budget.Verdict.duress
      | .invalid => Budget.Verdict.wrong
    owner.shared.write (bindIntent state)
    let clock := S25.spendClockGate owner.shared.config env expiry
    let env := { env with committed := some clock }
    if clock.isSome then return some (env, none)
    let charge := Budget.charge config (← owner.shared.pinBudget.get) env.nowMono verdict
    owner.shared.pinBudget.set charge.next
    return some (env, some charge)

def Owner.admitChannel (owner : Owner) (quota : Nat) (header : S25.ChannelHeader)
    (step : S25.ChannelHeader → S25.NodeState → S25.StepEnv → S25.StepResult) : IO S25.StepResult :=
  owner.shared.withStore owner.worker fun state => do
    let env ← S25Clock.sample owner.shared.clock state S25Clock.noInput
    let water := max state.chanHighWater env.rawWall
    let rows ← owner.shared.channelCharges.get
    let times := ((rows.find? (·.1 == header.peer)).map Prod.snd).getD []
    let live := times.filter (fun seen => water < seen + 60)
    let limited := live.length ≥ quota
    let retry := if limited then some (max 1 ((live.head?.getD water) + 60 - water)) else none
    if !state.poisoned then
      owner.shared.channelCharges.set ((header.peer, if limited then live else live ++ [water]) ::
        rows.filter (·.1 != header.peer))
    let result := step { header with quotaRetry := retry } state env
    owner.shared.write result.state
    return result

def acquireSpendStep (config : S25.Config) (state : S25.NodeState) (token : S25.SpendToken) : S25.StepResult :=
  S25.Node.step config state S25Clock.noInput (.acquireSpendToken token)

def releaseSpendStep (config : S25.Config) (state : S25.NodeState) (token : S25.SpendToken) : S25.StepResult :=
  S25.Node.step config state S25Clock.noInput (.releaseSpendToken token)

def Owner.acquireSpend (owner : Owner) : IO Bool :=
  owner.shared.withStore owner.worker fun state => do
    let result := acquireSpendStep owner.shared.config state owner.token
    owner.shared.write result.state
    return result.obs.body == .reply .ok

private def Shared.releasePermit (shared : Shared) (token : S25.SpendToken) : BaseIO Unit :=
  shared.owners.atomically (modify fun (generation, owners) =>
    (generation, owners.filter (· != token)))

private def Owner.release (owner : Owner) : IO Unit :=
  owner.shared.withStore owner.worker fun state => do
    let result := releaseSpendStep owner.shared.config state owner.token
    owner.shared.write result.state

/-- The job owns its permit through finalization. Waiters can time out or
    disconnect simply by ceasing to wait for the task. Refresh need not acquire a Spend token. -/
def Shared.spawnOwner (shared : Shared) (surface : S25.Surface) (run : Owner → IO α)
    (dispose : BaseIO Unit := pure ()) : IO (Task (Except IO.Error (Option α))) := do
  let admission : Except IO.Error (Option S25.SpendToken) ← shared.owners.atomically do
    if surface == .channel && (← shared.latches).poisoned then return .error (IO.userError "channel state poisoned")
    let (generation, owners) ← get
    let some permit := freePermit shared.config owners surface | return .ok none
    let token : S25.SpendToken := ⟨surface, permit, generation⟩
    set (generation + 1, token :: owners)
    return .ok (some token)
  let .ok (some token) := admission | do
    dispose
    return Task.pure (admission.map (fun _ => none))
  try
    Locks.spawn fun worker => do
      let owner : Owner := ⟨shared, worker, token⟩
      try
        try some <$> run owner
        finally owner.release
      finally
        dispose
        shared.releasePermit token
  catch error =>
    dispose
    shared.releasePermit token
    throw error

end Node.S25State
