import Node.S25State
import Node.Health
import Node.S25.VaultCache
import Node.Pending
import Node.Events

namespace Node.S25Http

structure Reads where
  private mk ::
  shared : S25State.Shared
  private pendingActive : Std.Mutex Bool
  peers : Option Health.Peers
  private chain : BaseIO VaultCache.Sync
  private setupAttempt : String

def create (shared : S25State.Shared) (peers : Option Health.Peers := none)
    (chain : BaseIO VaultCache.Sync := pure {})
    (setupAttempt := String.ofList (List.replicate 64 '0')) : BaseIO Reads :=
  return ⟨shared, ← Std.Mutex.new false, peers, chain, setupAttempt⟩

/-- `vault_chain_sync`: a projection of the cache refresher's last observation and nothing else. -/
def chainReport (sync : VaultCache.Sync) : Lean.Json := .mkObj
  [("state", .str sync.state.text), ("percent", Lean.toJson sync.percent),
   ("automatic_escape_chain_ready", .bool (sync.state == .ready))]

def healthObs (config : S25.Config) (view : Poison.Snapshot) (serving claimed : Bool) : S25.PublicObs :=
  (S25.Node.step config (view.applyTo (S25Config.initial config))
    { S25Clock.noInput with serving, generationClaimed := claimed
                            vaultWalletServing := view.walletServing } .health).obs

def pendingObs (config : S25.Config) (state : S25.NodeState) (env : S25.StepEnv) : S25.PublicObs :=
  (S25.Node.step config state env .pending).obs

def eventsObs (config : S25.Config) (state : S25.NodeState) (since : Nat) : S25.PublicObs :=
  (S25.Node.step config state S25Clock.noInput (.events since)).obs

def pendingReply (obs : S25.PublicObs) : Routes.Reply :=
  match obs.body with
  | .pending ids => Pending.reply ids
  | _ => Pending.failed

def Reads.health (reads : Reads) : BaseIO Routes.Reply := do
  let shared := reads.shared
  return Health.reply (healthObs shared.config (← shared.latches) shared.serving shared.generationClaimed).body
    (chainReport (← reads.chain)) reads.setupAttempt (← shared.historyUsed).toNat (← reads.peers.mapM (·.report))

def Reads.pending (reads : Reads) : IO Routes.Reply := do
  if (← reads.shared.latches).poisoned then return Pending.failed
  let admitted ← reads.pendingActive.atomically do
    if ← get then return false
    set true
    return true
  unless admitted do
    return if (← reads.shared.latches).poisoned then Pending.failed else Pending.busy
  let release := reads.pendingActive.atomically (set false)
  let job ← try
    Locks.spawn fun worker => do
      try
        if (← reads.shared.latches).poisoned then return Pending.failed
        let (state, env) ← reads.shared.timedSnapshot worker
        return pendingReply (pendingObs reads.shared.config state env)
      finally release
  catch error =>
    release
    throw error
  return (← IO.wait job).toOption.getD Pending.failed

/-- The core's answer over the alert queue alone (`API-18`): no lock but the queue's, so a
    poller never waits on signing, and a poisoned node still answers. -/
def Reads.events (reads : Reads) (since : Nat) : BaseIO Routes.Reply := do
  let (alerts, alertCursor) ← reads.shared.alerts
  let state := { S25Config.initial reads.shared.config with alerts, alertCursor }
  return Events.reply (eventsObs reads.shared.config state since).body

/-- Dispatch already-framed read requests, including the parser's bounded events cursor. -/
def Reads.respond (reads : Reads) (request : Http.Request) : IO Routes.Reply :=
  match Routes.resolve request.method request.path with
  | .error reply => pure reply
  | .ok .health => reads.health
  | .ok .pending => reads.pending
  | .ok .events => reads.events request.since
  | .ok _ => pure ⟨404, .empty⟩

end Node.S25Http
