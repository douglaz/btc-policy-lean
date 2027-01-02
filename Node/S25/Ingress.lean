import Node.S25State
import Node.S25.Reply
import Node.S25.Http
import Node.S25.Backend
import Node.S25.Partial
import Node.Server

namespace Node.S25Ingress

open S25

structure Authentication where
  valid : Bool
  signatureTag : Digest := 0
  detail : Option String := none

/-- The wire signature and PIN stay with the owning worker. The core receives
    the authentication result, salted Carrier identity, and local PIN verdict. -/
def evidence (cfg : S25.Config) (auth : Authentication) (carrier : Digest := 0)
    (pin : PinVerdict := .invalid) : S25.Config :=
  { cfg with crypto := { cfg.crypto with
      checkCoordinator := fun _ _ => auth.valid
      signatureTag := fun _ => auth.signatureTag
      carrierHash := fun _ => carrier
      pinVerdict := fun _ => pin } }

private def invalidMember : RawMember :=
  { bytes := .empty, tx := { inputs := [], outputs := [] }, facts := [], userSigs := [], hasNonWitnessUtxo := true,
    sizeLower := 0, sizeUpper := 0, retainedBytes := 0 }

def authFields (body : Wire.Body) : AuthFields :=
  { revision := Verifier.Encoding.wireRevision, nonce := body.nonce.data.toList, expiry := body.expiry,
    policyVersion := body.policyVersion, coordSig := [], shapeBytes := body.revisionFive.shapeLength }

def spendShape (body : Wire.Body) : SpendRequest :=
  ⟨authFields body, invalidMember, invalidMember, []⟩

def refreshShape (body : Wire.Body) : RefreshRequest :=
  ⟨authFields body, invalidMember⟩

def beginRefresh (cfg : S25.Config) (token : SpendToken) (request : RefreshRequest)
    (state : NodeState) (env : StepEnv) : StepResult :=
  S25.Node.stepBeginRefresh cfg state env request token

def finishRefresh (cfg : S25.Config) (token : SpendToken) (request : RefreshRequest)
    (subordinated unwind : Bool) (state : NodeState) (env : StepEnv) : StepResult :=
  S25.Node.stepEndRefresh cfg state env request token subordinated unwind

def rulingStep (cfg : S25.Config) (token : SpendToken) (request : SpendRequest) (phase : RulingPhase)
    (state : NodeState) (env : StepEnv) : StepResult :=
  S25.Node.step cfg state env (.rulingSpend token request phase)

def alternateStep (cfg : S25.Config) (claim : AlternateClaim) (unwind : Bool)
    (state : NodeState) (env : StepEnv) : StepResult :=
  S25.Node.step cfg state env (.completeAlternate claim unwind)

def beginSpend (cfg : S25.Config) (token : SpendToken) (request : SpendRequest)
    (state : NodeState) (env : StepEnv) : StepResult :=
  rulingStep cfg token request .begin state env

/-- What the finish step takes from the commit hold: its clock, with gate 13's decision when the node was still
    serving there, and its budget's answer. -/
def finishEnv (committed : Option (StepEnv × Option Budget.Charge)) (reg : StepEnv) (preflight : ChainView) : StepEnv :=
  { (committed.map Prod.fst).getD reg with
    registration := some reg.sample
    preflight := preflight
    transport := .retry
    pinBudgetOk := !(committed.bind Prod.snd).any (·.decision == .locked) }

def unwindSpend (cfg : S25.Config) (token : SpendToken) (request : SpendRequest) (auth : Authentication)
    (state : NodeState) : StepResult :=
  let intent := state.intents.find? (fun i => i.nonceKey == request.auth.nonce && i.ruling &&
    i.expiryWall == request.auth.expiry && i.signatureTag == auth.signatureTag)
  let carrier := (intent.map HolderIntent.carrierHash).getD 0
  rulingStep (evidence cfg auth carrier) token request .unwind state S25Clock.noInput

/-- One peer's answer to one Carrier send. `refused` means the relay fence no longer
    allows the write; a busy peer names the pause it wants. -/
inductive Relayed where
  | taken | busy (seconds : Nat) | unreachable | refused
  deriving BEq

/-- Sends one encoded Carrier to one peer. -/
abbrev Send := Http.Linker → NodeId → ByteArray → Nat → IO Bool → Http.WriteFence → IO Relayed

structure RelayPeer where
  id : NodeId
  due : Nat
  failures : Nat := 0

/-- A reserved Carrier that some peers have yet to take, each with the monotonic
    millisecond of its next attempt, starting with the first. The payload and its outbox
    charge live until the last of them takes it or its fence refuses. -/
structure Resend where
  id : Nat
  deadline : Nat
  waiting : List RelayPeer
  attempt : Locks.Section → NodeId → IO Relayed
  dispose : Locks.Section → IO Unit

/-- Every row holds a live outbox reservation, so the coordinator nonce limit and the
    outbox bound the queue. At most one worker runs per peer, so a silent peer delays
    only its own rows. -/
structure Resends where
  next : Nat := 0
  rows : List Resend := []
  workers : List NodeId := []

def Resends.add (queue : Resends) (deadline : Nat) (waiting : List RelayPeer)
    (attempt : Locks.Section → NodeId → IO Relayed) (dispose : Locks.Section → IO Unit) : List NodeId × Resends :=
  let idle := (waiting.map RelayPeer.id).filter (!queue.workers.contains ·)
  (idle, { next := queue.next + 1, rows := queue.rows ++ [⟨queue.next, deadline, waiting, attempt, dispose⟩]
           workers := queue.workers ++ idle })

/-- Expired rows can retire immediately. All other rows keep their enqueue order,
    including across retries. A peer with no row loses its worker. -/
def Resends.pick (queue : Resends) (peer : NodeId) (wall : Nat) : Option (Resend × RelayPeer) × Resends :=
  let mine := queue.rows.filterMap fun row => (row.waiting.find? (·.id == peer)).map (row, ·)
  match mine with
  | [] => (none, { queue with workers := queue.workers.filter (· != peer) })
  | first :: _ =>
    let next := match mine.find? (fun (row, _) => row.deadline < wall) with
      | some (row, wait) => (row, { wait with due := 0 })
      | none => first
    (some next, queue)

/-- Records one attempt. True once no peer waits for the row, which then leaves the queue. -/
def Resends.settle (queue : Resends) (id : Nat) (peer : NodeId) (again : Option RelayPeer) : Bool × Resends :=
  let rows := queue.rows.map fun row =>
    if row.id == id then
      { row with waiting := row.waiting.filter (·.id != peer) ++ again.toList }
    else row
  let (kept, done) := rows.partition (!·.waiting.isEmpty)
  (!done.isEmpty, { queue with rows := kept })

/-- A Spend ruling from its admission until its Carrier's first relay write starts, or until
    it ends with nothing to relay. `waiting` names the peers whose copy is held for it. -/
structure Ruling where
  id : Nat
  nonce : ByteArray
  done : IO.Promise Unit
  waiting : List NodeId := []

structure Rulings where
  next : Nat := 0
  rows : List Ruling := []

def Rulings.add (queue : Rulings) (nonce : ByteArray) (done : IO.Promise Unit) : Nat × Rulings :=
  (queue.next, { next := queue.next + 1, rows := queue.rows ++ [⟨queue.next, nonce, done, []⟩] })

/-- What a relayed copy does about the rulings registered for its nonce: wait for the first
    one, answer at once because a copy from the same peer already waits, or register its own
    when there is none. -/
inductive Joined where
  | wait (row : Ruling) | answer | own (id : Nat)

def Rulings.join (queue : Rulings) (nonce : ByteArray) (peer : NodeId) (done : IO.Promise Unit) :
    Joined × Rulings :=
  match queue.rows.find? (·.nonce.data == nonce.data) with
  | some row =>
    if row.waiting.contains peer then (.answer, queue) else
      (.wait row, { queue with rows := queue.rows.map fun other =>
        if other.id == row.id then { other with waiting := peer :: other.waiting } else other })
  | none => let (id, next) := queue.add nonce done; (.own id, next)

def Rulings.leave (queue : Rulings) (id : Nat) (peer : NodeId) : Rulings :=
  { queue with rows := queue.rows.map fun row =>
      if row.id == id then { row with waiting := row.waiting.filter (· != peer) } else row }

/-- One registered ruling: `finish` ends it, once, and resolves `done`. -/
structure Claim where
  done : IO.Promise Unit
  finish : BaseIO Unit

structure Local where
  wallet : ByteArray
  coordinator : ByteArray
  keys : Node.Request.Keys
  pinSlots : Configuration.PinSlots
  pinBudget : Budget.Config
  carrierSalt : ByteArray
  preflight : Bool → List (List Outpoint) → IO ChainView
  send : Send
  /-- Hears each peer whose Carrier was given up at its deadline. -/
  gaveUp : NodeId → IO Unit := fun _ => pure ()

def Local.fromConfig (config : Configuration.Loaded) (keys : Node.Request.Keys) (client : Rpc.Client)
    (send : Send) (gaveUp : NodeId → IO Unit := fun _ => pure ()) : IO Local := do
  let some salt ← Secret.randomBytes 32 | throw (IO.userError "cannot generate Carrier salt")
  return {
    wallet := config.vault.walletId
    coordinator := config.coordinator
    keys := keys
    pinSlots := config.pinSlots
    pinBudget := config.pinBudget
    carrierSalt := salt
    preflight := S25Backend.preflight client keys.witnessScript.data.toList
    send := send
    gaveUp := gaveUp }

structure Service where
  shared : S25State.Shared
  localConfig : Local
  identity : Envelope.Identity
  maxResponseMs : UInt64
  peerQuota : Nat
  resends : Std.Mutex Resends
  rulings : Std.Mutex Rulings
  /-- How long a relayed copy may wait for a registered ruling, in milliseconds. -/
  holdMs : Nat

/-- A held copy is answered before its sender's own send deadline: four fifths of
    `per_send_deadline_secs`, which every node is expected to share. -/
def holdWindow (perSendDeadline : Nat) : Nat := 800 * perSendDeadline

def Service.fromConfig (shared : S25State.Shared) (config : Configuration.Loaded)
    (prepared : Configuration.Prepared) (keys : Node.Request.Keys) (client : Rpc.Client)
    (send : Send) (gaveUp : NodeId → IO Unit := fun _ => pure ()) : IO Service := do
  let localConfig ← Local.fromConfig config keys client send gaveUp
  let responseMs := 10000 + 1000 * config.pinBudget.backoff.foldl max 0
  return ⟨shared, localConfig, Envelope.Identity.ofConfig config prepared,
    (min responseMs (UInt64.size - 1)).toUInt64, prepared.channel.perPeerQuotaPerMin,
    ← Std.Mutex.new {}, ← Std.Mutex.new {}, holdWindow prepared.channel.perSendDeadline⟩

/-- The node holds a Carrier of this nonce that is neither retired nor committed, so that a copy of it may
    still count a holder. The core answers a copy of any other one alike, whatever its signature is. -/
def awaitsReceipt (state : NodeState) (nonce : Nonce) : Bool :=
  state.intents.any fun i => i.nonceKey == nonce && !i.retired && !i.committed

/-- Lockdown spares a request its signature check. A `receipt`, a relayed copy of a Carrier that still
    awaits holders, is checked there too, because it may count one (`NCH-29`). -/
private def Service.authenticate (service : Service) (body : Wire.Body) (receipt : Bool) : IO Authentication := do
  let latch ← service.shared.latches
  if latch.poisoned || (latch.locked && !receipt) then return { valid := false }
  let (result, tag) ← Node.Request.authenticateTagged service.localConfig.wallet service.localConfig.coordinator
    body (body.kind == .spend)
  return match result with
    | .valid => { valid := true, signatureTag := tag.getD 0 }
    | .invalidHex => { valid := false, detail := some "coordinator signature is not canonical hex" }
    | .invalidDer => { valid := false, detail := some "coordinator signature is not canonical DER" }
    | .invalidSignature => { valid := false, detail := some "coordinator signature did not verify" }

private def Service.admit (service : Service) (owner : S25State.Owner) (body : Wire.Body)
    (step : Authentication → Nat → NodeState → StepEnv → StepResult) (relayed := false) :
    IO (Authentication × StepResult) :=
  let clock := service.shared.clock
  owner.transactWith fun before => do
    let mono := (S25Clock.nowMono ⟨clock.origin⟩ (← clock.nanos)).seconds
    let auth ← service.authenticate body
      (relayed && awaitsReceipt before (spendShape body).auth.nonce)
    let state := (← service.shared.latches).applyTo before
    let env ← S25Clock.sample clock state S25Clock.noInput
    return (auth, step auth mono state env)

def authDetail (auth : Authentication) (obs : PublicObs) : PublicObs :=
  match obs.body, auth.detail with
  | .reply (.refused value), some detail =>
    if value.code == .COORD_AUTH_INVALID && value.check == "coord_sig" then
      { obs with body := .reply (.refused { value with detail }) }
    else obs
  | _, _ => obs

private def Service.carrier (service : Service) (body : Wire.Body) : IO Digest :=
  let localConfig := service.localConfig
  Node.Request.withCoordinatorDigest localConfig.wallet body
    (Carrier.stretch (Configuration.carrierParams localConfig.pinSlots) localConfig.carrierSalt)

private def Service.pin (service : Service) (body : Wire.Body) : IO PinVerdict := do
  return match ← service.localConfig.pinSlots.classify body.pin with
    | .normal => .normal
    | .duress => .duress
    | .invalid => .invalid

private def psbtKey (encoded : @& ByteArray) : IO ByteArray := do
  let some decoded := Node.Request.decodeBase64 encoded | return .empty
  -- A copy: the decoded buffer is wiped.
  Secret.withBytes decoded fun bytes => return bytes.extract 0 bytes.size

private def Service.member (service : Service) (encoded key : ByteArray) : IO RawMember := do
  let policy := service.shared.config.policy
  let decoded ← Node.Request.coreMember service.localConfig.keys policy.threshold policy.members.length encoded (some key)
  return decoded.getD invalidMember

private def Service.spendMembers (service : Service) (body : Wire.Body) (shape : SpendRequest) : IO SpendRequest := do
  let hot ← service.member body.primary shape.hot.bytes
  let escape ← service.member body.escape shape.escape.bytes
  return { shape with hot, escape }

private def Service.preflight (service : Service) (body : Wire.Body) : IO ChainView := do
  let some primary ← Node.Request.preflightPoints body.primary | return {}
  if body.kind == .refresh then return ← service.localConfig.preflight true [primary]
  let some escape ← Node.Request.preflightPoints body.escape | return {}
  service.localConfig.preflight false [primary, escape]

def Relayed.retry (answer : Relayed) (wait : RelayPeer) (now remaining : Nat) : Option RelayPeer :=
  let due := fun seconds => now + 1000 * min (remaining + 1) (max 1 seconds)
  match answer with
  | .busy seconds => some { wait with due := due seconds }
  | .unreachable =>
    let seconds := match wait.failures with
      | 0 => 1
      | 1 => 2
      | 2 => 5
      | 3 => 10
      | _ => 30
    some { wait with due := due seconds, failures := min (wait.failures + 1) 4 }
  | .taken | .refused => none

/-- Drains one peer's rows, one attempt at a time, until none is left. Poison makes
    every row due, and its fence refuses it. -/
private def Service.resendTo (service : Service) (peer : NodeId) (worker : Locks.Section) : IO Unit := do
  let shared := service.shared
  repeat
    let wall ← if (← shared.latches).poisoned then pure (maxU64 + 1) else
      try shared.clock.unix catch _ => pure 0
    let some (row, wait) ← service.resends.atomically (modifyGet (·.pick peer wall)) | return
    let now ← IO.monoMsNow
    if now < wait.due then
      IO.sleep (min 1000 (wait.due - now)).toUInt32
      continue
    let answer ← if wall > row.deadline then pure .refused else
      try row.attempt worker peer catch _ => pure .refused
    let after ← try shared.clock.unix catch _ => pure wall
    let halted := (← shared.latches).poisoned
    if !halted && (row.deadline < after || (answer == .refused && row.deadline == after)) then
      try service.localConfig.gaveUp peer catch _ => pure ()
    let retryNow ← IO.monoMsNow
    let again := if halted || row.deadline < after then none else
      answer.retry wait retryNow (row.deadline - after)
    if ← service.resends.atomically (modifyGet (·.settle row.id peer again)) then
      try row.dispose worker catch _ => pure ()

/-- True once `done` is resolved. False when the monotonic millisecond `deadline` comes first. -/
private def settled (done : IO.Promise Unit) (deadline : Nat) : IO Bool := do
  let now ← IO.monoMsNow
  if deadline ≤ now then return ← IO.hasFinished done.result?
  let timer ← Std.Internal.UV.Timer.mk (min (deadline - now) (UInt64.size - 1)).toUInt64 false
  try
    let alarm ← timer.next
    IO.waitAny [done.result?.map (fun _ => true) (sync := true), alarm.result?.map (fun _ => false) (sync := true)]
  finally timer.stop

private def Service.claim (service : Service) (id : Nat) (done : IO.Promise Unit) : Claim :=
  ⟨done, do
    service.rulings.atomically (modify fun queue => { queue with rows := queue.rows.filter (·.id != id) })
    done.resolve ()⟩

/-- Registers a ruling for the nonce. The registry keeps its own copy of the nonce, which
    outlives the request body. -/
private def Service.beginRuling (service : Service) (nonce : ByteArray) : BaseIO Claim := do
  let done ← IO.Promise.new
  let id ← service.rulings.atomically (modifyGet (·.add (nonce.copySlice 0 .empty 0 nonce.size) done))
  return service.claim id done

/-- A relayed copy of a Spend waits while a ruling is registered for its nonce, so its
    receipt is resolved once the owner can count holders (NCH-29) and the answer does not
    depend on how long the ruling takes (F22). It waits until `holdBy` at most, and one copy
    for each sender: a second copy, or one whose wait ran out, is answered as the state
    stands. A copy that finds no ruling registers its own, since it may become the owner. -/
private def Service.joinRuling (service : Service) (nonce : ByteArray) (peer : NodeId) (holdBy : Nat) :
    IO Claim := do
  let done ← IO.Promise.new
  let own := nonce.copySlice 0 .empty 0 nonce.size
  repeat
    match ← service.rulings.atomically (modifyGet (·.join own peer done)) with
    | .own id => return service.claim id done
    | .answer => break
    | .wait row =>
      let finished ← settled row.done holdBy
      service.rulings.atomically (modify (·.leave row.id peer))
      unless finished do break
  done.resolve ()
  return ⟨done, pure ()⟩

/-- Hands the Carrier to every peer's sending worker at once and returns: one worker for
    each peer sends that peer's Carriers in order (NCH-9), so no reply waits for a relay
    and a silent peer delays only its own rows (SPN-35). The first write that starts marks
    the Carrier relayed under the store locks, then ends its ruling's registration through
    `finish`. The charged payload stays with the queue until every peer has taken it or its
    fence refuses, then is wiped before its row is released. True when the queue took the
    Carrier and with it the duty to run `finish`. -/
private def Service.propagate (service : Service) (owner : S25State.Owner) (body : Wire.Body)
    (result : StepResult) (finish : BaseIO Unit := pure ())
    (responded : Option (IO.Promise Unit) := none) : IO Bool := do
  let some (Effect.relay _ request _) := result.effects.head? | return false
  let some row := result.state.effectJournal.relays.find? (fun row => row.request == request) | return false
  let shared := service.shared
  let cfg := shared.config
  let started ← IO.mkRef false
  let release := fun worker => do
    let handedOff ← started.get
    shared.finish worker fun state => S25.Node.stepReleaseRelay cfg state S25Clock.noInput row handedOff
  let some payload := body.revisionFive.padded cfg.policy.maxMessage | do
    release owner.worker
    throw (IO.userError "admitted relay exceeds message bound")
  let dispose := fun worker => do
    Secret.wipe payload
    try release worker finally finish
  if row.recipients.isEmpty then
    dispose owner.worker
    return true
  let attempt := fun worker peer => do
    if let some response := responded then
      let _ ← IO.wait response.result?
    Secret.withBytes (Envelope.encodeBase64 payload) fun encoded =>
      service.localConfig.send shared.link peer encoded row.deadline (shared.relayAvailable worker row) fun write => do
        let submitted ← shared.relayWriteFence worker row do
          let submitted ← write
          if submitted.isSome then started.set true
          return submitted
        -- `finish` resolves a promise, which takes the runtime's task lock. A thread that cannot
        -- start holds that lock, so nothing may wait for it under the locks the deadline needs.
        if submitted.isSome then finish
        return submitted
  let now ← IO.monoMsNow
  let waiting := row.recipients.map fun peer => { id := peer, due := now : RelayPeer }
  let idle ← service.resends.atomically (modifyGet (·.add row.deadline waiting attempt dispose))
  for peer in idle do
    let _ ← Locks.spawn (service.resendTo peer)
  return true

/-- `SPN-18`: the back-off that the PIN budget prescribes, until the monotonic millisecond `holdBy` at most.
    The caller holds no lock. Zero seconds return at once. -/
private def delay (clock : Clock.Source) (seconds : Nat) (holdBy : Option Nat := none) : IO Unit := do
  let deadline := (← clock.nanos) + seconds * Clock.second
  repeat
    let left := (deadline - (← clock.nanos) + 999999) / 1000000
    let left := holdBy.elim left (min left <| · - (← IO.monoMsNow))
    if left == 0 then break
    IO.sleep (min 1000 left).toUInt32

/-- The verdict of a ruling, and the seconds of the back-off that its caller takes. -/
private def Service.runRuling (service : Service) (owner : S25State.Owner) (body : Wire.Body)
    (shape : SpendRequest) (auth : Authentication) : IO (StepResult × Nat) := do
  let cfg := service.shared.config
  try
    let pin ← service.pin body
    let carrier ← service.carrier body
    let checked := evidence cfg auth carrier pin
    let hot := { shape.hot with bytes := ← psbtKey body.primary }
    let escape := { shape.escape with bytes := ← psbtKey body.escape }
    let binding := { shape with hot, escape }
    let committed ← owner.chargePin service.localConfig.pinBudget pin body.expiry
      (fun state => state.bindRuling checked owner.token binding auth.signatureTag carrier pin)
    let charge := committed.bind Prod.snd
    let acquired ← if charge.any (·.decision == .pass) then owner.acquireSpend else pure false
    let preflight ← if acquired then service.preflight body else pure {}
    let result ← owner.transactIO fun state reg => do
      let env := finishEnv committed reg preflight
      let request ← if acquired && !state.refusesSigning &&
          (env.commitGate checked state body.expiry).isNone &&
          (spendClockGate checked (env.registrationSample state) body.expiry).isNone then
          service.spendMembers body binding
        else pure binding
      return rulingStep (if committed.isSome then checked else evidence cfg auth)
        owner.token request .finish state env
    return (result, (charge.map (·.delay)).getD 0)
  finally
    owner.finalize (unwindSpend cfg owner.token shape auth)

private def Service.signSpend (service : Service) (owner : S25State.Owner) (body : Wire.Body)
    (responded : Option (IO.Promise Unit)) : IO Routes.Reply := do
  let cfg := service.shared.config
  let shape := spendShape body
  let claim ← service.beginRuling body.nonce
  let queued ← IO.mkRef false
  try
    let (auth, started) ← service.admit owner body fun auth mono state env =>
      beginSpend (evidence cfg auth) owner.token shape state { env with nowMono := mono, transport := .retry }
    let (result, pause) ← if started.state.rulingOwned owner.token shape then
        service.runRuling owner body shape auth
      else pure (started, 0)
    -- The relay waits for this reply in any case, and a row queued before the back-off would hold up
    -- the worker that sends each peer's Carriers in order.
    delay service.shared.clock pause
    queued.set (← service.propagate owner body result claim.finish responded)
    return S25Reply.encode cfg.policy .sign (authDetail auth result.obs)
  finally
    unless ← queued.get do claim.finish

private def Service.runRefresh (service : Service) (owner : S25State.Owner) (body : Wire.Body) :
    IO (Authentication × StepResult) := do
  let shape := refreshShape body
  let (auth, started) ← service.admit owner body fun auth _ =>
    beginRefresh (evidence service.shared.config auth) owner.token shape
  if started.obs.body != .reply .ok then return (auth, started)
  let cfg := evidence service.shared.config auth
  let subordinate := started.state.subordinated started.obs.clocks.nowEff
  try
    let key ← psbtKey body.primary
    let preflight ← if subordinate then pure {} else service.preflight body
    let result ← owner.transactIO fun state env => do
      let request ← if !state.refusesSigning && (expiryGate cfg env body.expiry).isNone then
          pure { shape with refresh := ← service.member body.primary key }
        else pure shape
      return finishRefresh cfg owner.token request subordinate false state { env with preflight, transport := .retry }
    return (auth, result)
  finally owner.finalize fun state => finishRefresh cfg owner.token shape subordinate true state S25Clock.noInput

private def Service.signRefresh (service : Service) (owner : S25State.Owner) (body : Wire.Body)
    (responded : Option (IO.Promise Unit)) : IO Routes.Reply := do
  let (auth, result) ← service.runRefresh owner body
  let _ ← service.propagate owner body result (responded := responded)
  return S25Reply.encode service.shared.config.policy .sign (authDetail auth result.obs)

private def Service.signJob (service : Service) (owner : S25State.Owner) (body : Wire.Body)
    (responded : Option (IO.Promise Unit)) : IO Routes.Reply := do
  match body.kind with
  | .spend => service.signSpend owner body responded
  | .refresh => service.signRefresh owner body responded

/-- The `/sign` admission: one owned permit, a response deadline, and a job that
    keeps its permit through its own finalizer after the deadline passes. -/
def respondWithin (shared : S25State.Shared) (deadlineMs : UInt64) (run : S25State.Owner → IO Routes.Reply)
    (dispose : BaseIO Unit) : IO Routes.Reply := do
  let job ← shared.spawnOwner .sign run dispose
  let timer ← Std.Internal.UV.Timer.mk deadlineMs false
  try
    let alarm ← timer.next
    match ← IO.waitAny [job.map some (sync := true), alarm.result?.map (fun _ => none) (sync := true)] with
    | some (.ok (some reply)) => return reply
    | some (.ok none) => return .error 429 "sign capacity exhausted"
    | some (.error _) => return .error 500 "internal signing failure"
    | none => return .error 408 "signing deadline exceeded"
  finally timer.stop

/-- The job owns the parsed body and wipes it when it ends, after any response deadline. -/
def Service.signBody (service : Service) (body : Wire.Body) (responded : Option (IO.Promise Unit) := none) :
    IO Routes.Reply :=
  respondWithin service.shared service.maxResponseMs (fun owner => service.signJob owner body responded) body.wipe

def Service.sign (service : Service) (length : Nat) (receive : USize → IO ByteArray)
    (responded : Option (IO.Promise Unit) := none) : IO Routes.Reply := do
  match ← Routes.readSign length receive with
  | .error reply => return reply
  | .ok body => service.signBody body responded

/-- The connection as the core reads it: plaintext loopback, or TLS named by the pinned
    endpoint it arrived at and the sealed channel key its caller's certificate is bound to. A
    TLS caller bound to no member has key zero, which no manifest pins. -/
def arrivalLink (identity : Envelope.Identity) (arrival : Routes.Arrival) : Link :=
  let key := match arrival.caller with
    | .member index => ((identity.members.drop index).head?.map fun member => S25Config.keyDigest member.channelKey).getD 0
    | _ => 0
  if arrival.caller == .loopback then .loopback
  else .mutualTls (S25Config.endpointDigest arrival.endpoint) key

/-- The member a TLS connection's certificate is bound to. A TLS caller bound to none is held
    to this node's own id, which no envelope may name as its sender. -/
def boundSender (identity : Envelope.Identity) : Routes.Caller → Option Nat
  | .loopback => none
  | .member index => some (((identity.members.drop index).head?.map (·.peer.id)).getD identity.id)
  | _ => some identity.id

def channelAdmissionStep (cfg : S25.Config) (token : SpendToken) (header : ChannelHeader)
    (state : NodeState) (env : StepEnv) : StepResult :=
  let placeholder : RefreshRequest := ⟨⟨5, [], 0, 0, [], 0⟩, invalidMember⟩
  S25.Node.stepChannelGuard cfg state env header placeholder token

inductive ChannelAdmission where
  | fresh | stale
  deriving BEq

def channelAdmission (obs : PublicObs) : Option ChannelAdmission :=
  match obs.body with
  | .reply .ok => some .fresh
  | .reply (.rejected .STALE_TIMESTAMP) => some .stale
  | _ => none

def resumeRelay (cfg : S25.Config) (token : SpendToken) (header : ChannelHeader)
    (admission : ChannelAdmission) (request : Request) (state : NodeState) (env : StepEnv) : StepResult :=
  S25.Node.stepAdmittedRelay cfg state env header request token (admission == .stale)

private def Service.resolveAlternate (service : Service) (owner : S25State.Owner) (auth : Authentication)
    (body : Wire.Body) (result : StepResult) : IO StepResult := do
  let some work := result.state.alternateWork | return result
  unless work.claim.owner == owner.token do return result
  let cfg := service.shared.config
  try
    let carrier ← service.carrier body
    owner.transact (alternateStep (evidence cfg auth carrier) work.claim false)
  finally
    owner.finalize fun state => alternateStep cfg work.claim true state S25Clock.noInput

private def channelAck (result : StepResult) : StepResult :=
  { result with obs := { result.obs with status := 200, body := .reply .ok } }

/-- A copy that owns the ruling answers once its own relay has begun, so the sender is
    counted on this exchange, or at once when nothing is relayed. It does not wait for any
    peer's answer. A back-off holds the answer until `holdBy` at most, so the sender does not
    take this node for a silent one. -/
private def Service.relaySpend (service : Service) (owner : S25State.Owner) (link : Link)
    (header : ChannelHeader) (body : Wire.Body) (admission : ChannelAdmission) (holdBy : Nat) :
    IO StepResult := do
  let shape := spendShape body
  let claim ← service.joinRuling body.nonce header.peer holdBy
  let queued ← IO.mkRef false
  try
    let (auth, started) ← service.admit owner body (relayed := admission == .fresh) fun auth mono state env =>
      let cfg := evidence service.shared.config auth
      if admission == .stale || state.poisoned || state.nonceLog.any (fun n => n.key == shape.auth.nonce && n.live env) then
        S25Partial.onLink link (resumeRelay cfg owner.token header admission (.spend shape)) state env
      else channelAck (beginSpend cfg owner.token shape state { env with nowMono := mono, transport := .retry })
    if started.state.rulingOwned owner.token shape then
      let (finished, pause) ← service.runRuling owner body shape auth
      queued.set (← service.propagate owner body finished claim.finish)
      if ← queued.get then let _ ← settled claim.done holdBy
      delay service.shared.clock pause (some holdBy)
      owner.transact
        (S25Partial.onLink link
          (resumeRelay (evidence service.shared.config auth) owner.token header admission (.spend shape)))
    else service.resolveAlternate owner auth body started
  finally
    unless ← queued.get do claim.finish

private def Service.relayRefresh (service : Service) (owner : S25State.Owner) (link : Link)
    (header : ChannelHeader) (body : Wire.Body) (admission : ChannelAdmission) : IO StepResult := do
  if admission == .stale then
    return ← owner.transact
      (S25Partial.onLink link
        (resumeRelay service.shared.config owner.token header admission (.refresh (refreshShape body))))
  let (_, result) ← service.runRefresh owner body
  if result.state.poisoned then
    return { result with obs := { result.obs with status := 500, body := .reply (.error .integrity) } }
  return channelAck result

private def Service.receivePayload (service : Service) (owner : S25State.Owner) (link : Link)
    (header : ChannelHeader) (kind payload : ByteArray) (admission : ChannelAdmission) (holdBy : Nat) :
    IO Routes.Reply := do
  if Secret.equalBytes kind "partial".toUTF8 then
    if admission == .stale then return Channel.rejected .STALE_TIMESTAMP
    return ← S25Partial.receivePartial owner service.shared.config link header payload
  let invalid := if admission == .stale then .STALE_TIMESTAMP else Envelope.Rejection.MALFORMED_PAYLOAD
  if !Secret.equalBytes kind "request".toUTF8 then
    return Channel.rejected (if admission == .stale then .STALE_TIMESTAMP else .UNKNOWN_MSG_TYPE)
  unless Wire.canonicalBase64 payload do return Channel.rejected invalid
  let some decoded := Node.Request.decodeBase64 payload | return Channel.rejected invalid
  let bound := service.shared.config.policy.maxMessage
  let result ← Wire.withRevisionFiveRelay decoded bound fun body => do
    let result ← if body.kind == .spend then
        service.relaySpend owner link header body admission holdBy
      else service.relayRefresh owner link header body admission
    let _ ← service.propagate owner body result
    return S25Reply.encode service.shared.config.policy .channel result.obs
  return result.toOption.getD (Channel.rejected invalid)

def channelPoisonReply (poisoned : Bool) : Option Routes.Reply :=
  if poisoned then some Channel.failed else none

private def Service.channelJob (service : Service) (owner : S25State.Owner) (arrival : Routes.Arrival)
    (length : Nat) (read : IO Channel.Read) : IO Routes.Reply := do
  let link := arrivalLink service.identity arrival
  let holdBy := (← IO.monoMsNow) + service.holdMs
  if let some reply := channelPoisonReply (← service.shared.latches).poisoned then return reply
  let cfg := service.shared.config
  if length > cfg.policy.maxMessage then return Channel.rejected .OVERSIZED_BODY
  match ← read with
  | .timeout => return Channel.limited 1
  | .malformed => return Channel.rejected .MALFORMED_JSON
  | .body bytes => Secret.withBytes bytes fun bytes => do
    if bytes.size != length then return Channel.rejected .MALFORMED_JSON
    let result ← Envelope.receive service.identity bytes (fun outer kind payload => do
      let header : ChannelHeader := {
        peer := outer.sender, authOk := true, revision := outer.protocol,
        nonce := outer.nonce.data.toList, sentAt := outer.timestamp }
      let checked ← owner.admitChannel service.peerQuota header fun header =>
        S25Partial.onLink link (channelAdmissionStep cfg owner.token header)
      match channelAdmission checked.obs with
      | none => return S25Reply.encode cfg.policy .channel checked.obs
      | some admission => service.receivePayload owner link header kind payload admission holdBy)
      (boundSender service.identity arrival.caller)
    return match result with
      | .error reason => Channel.rejected reason
      | .ok reply => reply

def Service.channel (service : Service) (length : Nat) (read : IO Channel.Read)
    (arrival : Routes.Arrival := {}) : IO Routes.Reply := do
  if let some reply := channelPoisonReply (← service.shared.latches).poisoned then return reply
  let job ← service.shared.spawnOwner .channel (fun owner => service.channelJob owner arrival length read)
  match ← IO.wait job with
  | .error _ => return Channel.failed
  | .ok none => return Channel.limited 1
  | .ok (some reply) => return reply

def Service.handlers (service : Service) (reads : S25Http.Reads) : Server.Handlers :=
  { channelBound := service.shared.config.policy.maxMessage
    sign := fun length read responded => service.sign length read (some responded)
    channel := fun arrival length read _ => service.channel length read arrival
    read := fun _ request => reads.respond request }

end Node.S25Ingress
