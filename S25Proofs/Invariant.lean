prelude
import S25Core
import Init.Omega

namespace S25

/-- What one request's worker supplies in place of the four sealed oracles only it can
evaluate: the coordinator check, the signature tag, the salted Carrier identity and the PIN
verdict. A call reads everything else from the sealed configuration. -/
structure Evidence where
  checkCoordinator : Digest → Request → Bool
  signatureTag : Signature → Digest
  carrierHash : SpendRequest → Digest
  pinVerdict : Bytes → PinVerdict

/-- The sealed configuration with one call's evidence in place of those four oracles. -/
def Config.withEvidence (cfg : Config) (e : Evidence) : Config :=
  { cfg with crypto := { cfg.crypto with
      checkCoordinator := e.checkCoordinator
      signatureTag := e.signatureTag
      carrierHash := e.carrierHash
      pinVerdict := e.pinVerdict } }

/-- The sealed configuration's own four oracles. -/
def Config.sealedEvidence (cfg : Config) : Evidence :=
  ⟨cfg.crypto.checkCoordinator, cfg.crypto.signatureTag, cfg.crypto.carrierHash, cfg.crypto.pinVerdict⟩

theorem Config.withSealedEvidence (cfg : Config) : cfg.withEvidence cfg.sealedEvidence = cfg := rfl

/-- One store write of the running node that goes through `Node.stepWith`: the full step, and
the seven steps of `S25Core.Node` the runtime splits a request into. -/
inductive NodeCall where
  | step (env : StepEnv) (action : Action)
  | channelGuard (env : StepEnv) (header : ChannelHeader) (placeholder : RefreshRequest) (token : SpendToken)
  | admittedRelay (env : StepEnv) (header : ChannelHeader) (req : Request) (token : SpendToken) (stale : Bool)
  | admittedPartial (env : StepEnv) (header : ChannelHeader) (msg : PartialMessage)
  | beginRefresh (env : StepEnv) (req : RefreshRequest) (owner : SpendToken)
  | endRefresh (env : StepEnv) (req : RefreshRequest) (owner : SpendToken)
      (subordinatedAtAdmission unwind : Bool)
  | releaseRelay (env : StepEnv) (row : RelayReservation) (handedOff : Bool)
  | markRelayed (env : StepEnv) (row : RelayReservation)

/-- The call as the node runs it. -/
def NodeCall.result (cfg : Config) (s : NodeState) : NodeCall → StepResult
  | .step env action => Node.step cfg s env action
  | .channelGuard env header placeholder token => Node.stepChannelGuard cfg s env header placeholder token
  | .admittedRelay env header req token stale => Node.stepAdmittedRelay cfg s env header req token stale
  | .admittedPartial env header msg => Node.stepAdmittedPartial cfg s env header msg
  | .beginRefresh env req owner => Node.stepBeginRefresh cfg s env req owner
  | .endRefresh env req owner subordinated unwind => Node.stepEndRefresh cfg s env req owner subordinated unwind
  | .releaseRelay env row handedOff => Node.stepReleaseRelay cfg s env row handedOff
  | .markRelayed env row => Node.stepMarkRelayed cfg s env row

def NodeCall.env : NodeCall → StepEnv
  | .step env _ | .channelGuard env _ _ _ | .admittedRelay env _ _ _ _ | .admittedPartial env _ _
  | .beginRefresh env _ _ | .endRefresh env _ _ _ _ | .releaseRelay env _ _ | .markRelayed env _ => env

/-- The action a call's commit runs as. -/
def NodeCall.action : NodeCall → Action
  | .step _ action => action
  | .channelGuard _ header placeholder token => .receiveRelay header (.refresh placeholder) token
  | .admittedRelay _ header req token _ => .receiveRelay header req token
  | .admittedPartial _ header msg => .receivePartial header msg
  | .beginRefresh _ req _ | .endRefresh _ req _ _ _ => .ingressRefresh req
  | .releaseRelay _ row _ | .markRelayed _ row => .dispatchRelay row.nonce

/-- The work a call hands to `Node.stepWith`. -/
def NodeCall.advance (cfg : Config) (s : NodeState) : NodeCall → StepEnv → Transition Effect
  | .step _ action => fun env => Node.run cfg s env action
  | .channelGuard _ header _ _ => fun env =>
    match s.checkChannel cfg env header with
    | .ok next => ⟨next, .ok, []⟩
    | .error refusal => refusal.withoutEffects
  | .admittedRelay _ header req token stale => fun env =>
    Node.runRelay cfg env header req token (if stale then .error (.refuse s .channelStale) else .ok s)
  | .admittedPartial _ header msg => fun env => (s.storePartial cfg env header.peer msg).withoutEffects
  | .beginRefresh _ req owner => fun env =>
    (s.beginRefresh cfg env owner req).mapEffects (fun r => .relay r.recipient r.request r.wireBytes)
  | .endRefresh _ req owner subordinated unwind => fun env =>
    (s.endRefresh cfg env owner req subordinated unwind).mapEffects (fun r =>
      .relay r.recipient r.request r.wireBytes)
  | .releaseRelay _ row handedOff => fun _ => ⟨s.releaseRelay row handedOff, .ok, []⟩
  | .markRelayed _ row => fun _ => ⟨s.markRelayed row, .ok, []⟩

/-- Every call is one `Node.stepWith` commit of its own work. -/
theorem NodeCall.result_eq (cfg : Config) (s : NodeState) (c : NodeCall) :
    c.result cfg s = Node.stepWith cfg s c.env c.action (c.advance cfg s) := by
  cases c <;> rfl

/-- The calls the runtime makes for a peer's message (`relayed_steps_are_peer_calls` in
`Node.S25Agreement`): the envelope guard, the admitted relay or partial, and the calls that rule on
a relayed request, from its permit to the release of its own relay. A local request runs the
latter too. -/
def NodeCall.peer : NodeCall → Bool
  | .step _ action => action.channel || match action with
    | .acquireSpendToken .. | .releaseSpendToken .. | .rulingSpend .. | .completeAlternate .. => true
    | _ => false
  | _ => true

/-- A store write the runtime makes outside `Node.stepWith`. -/
inductive NodeWrite where
  /-- A ruling's worker installs its slow result in its own intent (`NodeState.bindRuling`). -/
  | bindIntent (intent : HolderIntent) (carrier : Digest) (duress : Bool) (pair : Option (Digest × Digest))
  /-- The outcome of a partial whose write started (`NodeState.recordPartialDispatch`). -/
  | partialDispatch (entry : QueueEntry) (outcome : Delivery)
  /-- The backend answer to a handoff whose write started (`NodeState.recordBackendResult`). -/
  | backendResult (effectId : Nat) (result : BackendResult)
  /-- The latches and the heartbeat as the guard publishes them (`Poison.Snapshot.applyTo`). -/
  | latches (lockedDown poisoned : Bool) (tick : Option Nat)

def NodeWrite.apply (s : NodeState) : NodeWrite → NodeState
  | .bindIntent intent carrier duress pair =>
    s.putIntent { intent with
      carrierHash := carrier
      localDuress := duress
      spendCommitId := pair.map Prod.fst
      boundPair := pair }
  | .partialDispatch entry outcome => s.recordPartialDispatch entry outcome
  | .backendResult effectId result => s.recordBackendResult effectId result
  | .latches lockedDown poisoned tick => { s with lockedDown, poisoned, lastDeadlineTick := tick }

/-- What the runtime guarantees of a direct write: a worker rebinds only an unretired ruling
intent the state holds, and the guard never lowers a latch. -/
def NodeWrite.admissible (s : NodeState) : NodeWrite → Prop
  | .bindIntent intent _ _ _ => intent ∈ s.intents ∧ intent.ruling = true ∧ intent.retired = false
  | .latches lockedDown poisoned _ =>
    (s.lockedDown = true → lockedDown = true) ∧ (s.poisoned = true → poisoned = true)
  | _ => True

/-- A write of the store. The guard's own write is the only other one. -/
def NodeWrite.store : NodeWrite → Prop
  | .latches .. => False
  | _ => True

/-- The states the running node can hold. Every call runs under the sealed configuration with
that call's own evidence, so the full step under one fixed configuration is one case of `call`. -/
inductive Reachable (cfg : Config) : NodeState → Prop where
  | initial : Reachable cfg (Node.initial cfg)
  | call {state} : Reachable cfg state → ∀ (evidence : Evidence) (call : NodeCall),
      Reachable cfg (call.result (cfg.withEvidence evidence) state).state
  | write {state} : Reachable cfg state → ∀ write : NodeWrite, write.admissible state →
      Reachable cfg (write.apply state)

theorem Reachable.step {cfg : Config} {state : NodeState} (reach : Reachable cfg state)
    (env : StepEnv) (action : Action) : Reachable cfg (Node.step cfg state env action).state :=
  reach.call cfg.sealedEvidence (.step env action)

theorem addAuthorityKeeps (log : List Authority) (key old : Authority) (h : old ∈ log) :
    old ∈ Federation.addAuthority log key := by
  unfold Federation.addAuthority
  split
  · exact h
  · exact List.mem_append_left _ h

theorem collectKeepsAuthority (w : Federation) (node : NodeId) (result : StepResult)
    (key : Authority) (h : key ∈ w.exposedAuthority) :
    key ∈ (w.collect node result).exposedAuthority := by
  change key ∈ List.foldl _ w.exposedAuthority result.effects
  generalize result.effects = effects
  generalize w.exposedAuthority = log at h ⊢
  induction effects generalizing log with
  | nil => exact h
  | cons e rest ih =>
    simp only [List.foldl_cons]
    cases e with
    | authority row => exact ih _ (addAuthorityKeeps _ row.authority key h)
    | relay | wirePartial | handoff => exact ih _ h

theorem armStopsHot (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (hot : c.role = .hot) (armed : s.armed = true) :
    c.eligible cfg s env = false := by
  simp [Candidate.eligible, hot, armed]

theorem eligibleHotMature (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (hot : c.role = .hot) (eligible : c.eligible cfg s env = true) :
    c.reservedAt ≤ env.nowMono ∧ cfg.policy.hold ≤ env.nowMono - c.reservedAt := by
  simp [Candidate.eligible, hot, Candidate.holdMature, Bool.and_eq_true] at eligible
  omega

theorem tickLocks (cfg : Config) (s : NodeState) (env : StepEnv) :
    (Node.step cfg s env .deadlineTick).state.lockedDown =
      (s.lockedDown || s.cutoff (env.effective s).nowEff) := by
  rfl

theorem poisonLocks (cfg : Config) (s : NodeState) (env : StepEnv) :
    (Node.step cfg s env .poisonLatch).state.poisoned = true ∧
      (Node.step cfg s env .poisonLatch).state.lockedDown = true := by
  exact ⟨rfl, rfl⟩

end S25
