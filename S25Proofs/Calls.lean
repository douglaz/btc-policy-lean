prelude
import S25Proofs.Transport
import S25Proofs.Witness
import S25Proofs.Freeze

/-! # Every transition of the running node

The six laws speak of `Node.step` under one sealed configuration. The running node also commits
the seven split steps of `S25Core.Node`, runs every call under the evidence its own worker
supplies, and writes three records and the guard's latches straight into its state. `Reachable`
is closed under all of them. This file carries the single-node laws over: what `law2`, `law4`
and `law6` state of a full step holds of every `NodeCall` under any `Evidence`, and every
`NodeWrite` keeps the invariants those laws read. -/

namespace S25

/-! ## A call's evidence changes no sealed check -/

theorem eligibleEvidence (cfg : Config) (evidence : Evidence) (s : NodeState) (env : StepEnv)
    (c : Candidate) : c.eligible (cfg.withEvidence evidence) s env = c.eligible cfg s env := rfl

theorem finalHandoffEvidence (cfg : Config) (evidence : Evidence) (s : NodeState) (env : StepEnv)
    (c : Candidate) (final : FinalEvidence) :
    c.finalHandoff (cfg.withEvidence evidence) s env final = c.finalHandoff cfg s env final := rfl

/-- Eligibility and the final handoff checks read the sealed policy and keys, and none of the
four oracles a call supplies. -/
theorem eligibleOriginEvidence {cfg : Config} {evidence : Evidence} {s : NodeState} {env : StepEnv}
    {e : Effect} {tx : CheckedTx} (origin : EligibleOrigin (cfg.withEvidence evidence) s env e tx) :
    EligibleOrigin cfg s env e tx := by
  obtain ⟨c, resident, member, eligible, accepted, rest⟩ := origin
  refine ⟨c, resident, member, eligible, accepted, ?_⟩
  cases e with
  | authority row => exact rest
  | handoff kind exactTx outcome => exact rest
  | relay recipient request bytes => trivial
  | wirePartial recipient message outcome => trivial

/-! ## What a call emits -/

theorem memNilElim {α : Type} {a : α} {p : Prop} (h : a ∈ ([] : List α)) : p := by
  simp at h

/-- Every effect a commit emits was emitted by the work it commits. -/
theorem stepWithEffects (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) (e : Effect)
    (emitted : e ∈ (Node.stepWith cfg s env action advance).effects) :
    e ∈ (advance (env.effective s)).effects := by
  simp only [Node.stepWith, Node.commitLedger] at emitted
  split at emitted
  · split at emitted <;> split at emitted <;> contradiction
  · split at emitted
    · exact emitted
    · contradiction

/-- A split step emits relays and nothing else: no partial authority, no partial on the wire and
no handoff. -/
theorem splitAdvanceRelays (cfg : Config) (s : NodeState) (env : StepEnv) (call : NodeCall) (e : Effect)
    (emitted : e ∈ (call.advance cfg s env).effects) :
    (∃ input action, call = .step input action) ∨
      ∃ recipient request bytes, e = .relay recipient request bytes := by
  have relayed : ∀ T : Transition RelayDelivery,
      e ∈ (T.mapEffects (fun r => .relay r.recipient r.request r.wireBytes)).effects →
      ∃ recipient request bytes, e = .relay recipient request bytes := by
    intro T sent
    obtain ⟨relay, _, rfl⟩ := List.mem_map.mp sent
    exact ⟨_, _, _, rfl⟩
  cases call with
  | step input action => exact .inl ⟨input, action, rfl⟩
  | channelGuard _ header _ _ =>
    simp only [NodeCall.advance] at emitted
    split at emitted <;> exact memNilElim emitted
  | admittedRelay _ header req token stale =>
    cases stale
    · exact .inr (relayed (s.receiveRelay cfg env header.peer req token) emitted)
    · exact memNilElim emitted
  | admittedPartial _ header msg => exact memNilElim emitted
  | beginRefresh _ req owner => exact .inr (relayed (s.beginRefresh cfg env owner req) emitted)
  | endRefresh _ req owner subordinated unwind =>
    exact .inr (relayed (s.endRefresh cfg env owner req subordinated unwind) emitted)
  | releaseRelay _ row handedOff => exact memNilElim emitted
  | markRelayed _ row => exact memNilElim emitted

theorem advanceAuthorityHasOrigin (cfg : Config) (s : NodeState) (env : StepEnv) (call : NodeCall)
    (e : Effect) (tx : CheckedTx) (emitted : e ∈ (call.advance cfg s env).effects)
    (authority : tx ∈ e.authorizedMember) : EligibleOrigin cfg s env e tx := by
  rcases splitAdvanceRelays cfg s env call e emitted with ⟨input, action, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact runAuthorityHasOrigin cfg s env action e tx emitted authority
  · contradiction

/-- Every partial authority and every handoff a call emits has an eligible, accepted resident
candidate behind it, judged by the sealed configuration. Only the full step emits either. -/
theorem callAuthorityHasOrigin (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall)
    (e : Effect) (tx : CheckedTx)
    (emitted : e ∈ (call.result (cfg.withEvidence evidence) s).effects)
    (authority : tx ∈ e.authorizedMember) : EligibleOrigin cfg s (call.env.effective s) e tx := by
  rw [NodeCall.result_eq] at emitted
  exact eligibleOriginEvidence
    (advanceAuthorityHasOrigin (cfg.withEvidence evidence) s _ call e tx
      (stepWithEffects (cfg.withEvidence evidence) s call.env call.action _ e emitted) authority)

/-! ## Poison -/

/-- A commit on a poisoned node emits nothing when its work emits nothing off the channel. On
the channel the commit answers before it runs any work. -/
theorem stepWithPoisonQuiet (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) (poison : s.poisoned = true)
    (quiet : action.channel = false → (advance (env.effective s)).effects = []) :
    (Node.stepWith cfg s env action advance).effects = [] := by
  unfold Node.stepWith
  simp only [Node.commitLedger]
  cases channel : action.channel
  · repeat' split
    all_goals first | rfl | exact quiet channel
  · simp only [poison, Bool.and_self, ite_true]
    cases refused : action.linkRefused cfg.policy cfg.member.node env.link <;>
      cases framing : env.framing <;>
      simp only [StepEnv.effective, framing, refused, ite_true, Bool.false_eq_true, ite_false]
    all_goals repeat' split
    all_goals rfl

theorem channelNotDirect {action : Action} (direct : action.channel = false)
    (channel : action.channel = true) : False := by
  rw [channel] at direct
  contradiction

/-- A call on a poisoned node emits nothing when its work emits nothing off the channel. -/
theorem callQuietOfAdvance (cfg : Config) (s : NodeState) (call : NodeCall) (poison : s.poisoned = true)
    (quiet : call.action.channel = false → (call.advance cfg s (call.env.effective s)).effects = []) :
    (call.result cfg s).effects = [] :=
  (congrArg StepResult.effects (NodeCall.result_eq cfg s call)).trans
    (stepWithPoisonQuiet cfg s call.env call.action (call.advance cfg s) poison quiet)

theorem beginRefreshPoisonQuiet (cfg : Config) (s : NodeState) (env : StepEnv) (owner : SpendToken)
    (req : RefreshRequest) (poison : s.poisoned = true) :
    (s.beginRefresh cfg env owner req).effects = [] := by
  unfold NodeState.beginRefresh
  try dsimp only
  rw [admitNoncePoisoned cfg s _ _ poison]
  rfl

theorem endRefreshPoisonQuiet (cfg : Config) (s : NodeState) (env : StepEnv) (owner : SpendToken)
    (req : RefreshRequest) (subordinated unwind : Bool) (poison : s.poisoned = true) :
    (s.endRefresh cfg env owner req subordinated unwind).effects = [] := by
  have refuses : s.refusesSigning = true := by simp [NodeState.refusesSigning, poison]
  unfold NodeState.endRefresh
  simp only [Id.run, refuses, ite_true]
  repeat' split
  all_goals rfl

/-- A poisoned node emits no effect through any call. -/
theorem callPoisonQuiet (cfg : Config) (s : NodeState) (call : NodeCall) (poison : s.poisoned = true) :
    (call.result cfg s).effects = [] := by
  cases call with
  | step env action =>
    simp only [NodeCall.result]
    exact poisonQuiet cfg s env action poison
  | channelGuard env header placeholder token =>
    exact callQuietOfAdvance cfg s (.channelGuard env header placeholder token) poison
      (fun direct => (channelNotDirect direct rfl).elim)
  | admittedRelay env header req token stale =>
    exact callQuietOfAdvance cfg s (.admittedRelay env header req token stale) poison
      (fun direct => (channelNotDirect direct rfl).elim)
  | admittedPartial env header msg =>
    exact callQuietOfAdvance cfg s (.admittedPartial env header msg) poison
      (fun direct => (channelNotDirect direct rfl).elim)
  | beginRefresh env req owner =>
    refine callQuietOfAdvance cfg s (.beginRefresh env req owner) poison (fun _ => ?_)
    simp only [NodeCall.advance, Transition.mapEffects, List.map_eq_nil_iff]
    exact beginRefreshPoisonQuiet cfg s _ owner req poison
  | endRefresh env req owner subordinated unwind =>
    refine callQuietOfAdvance cfg s (.endRefresh env req owner subordinated unwind) poison (fun _ => ?_)
    simp only [NodeCall.advance, Transition.mapEffects, List.map_eq_nil_iff]
    exact endRefreshPoisonQuiet cfg s _ owner req subordinated unwind poison
  | releaseRelay env row handedOff =>
    exact callQuietOfAdvance cfg s (.releaseRelay env row handedOff) poison (fun _ => rfl)
  | markRelayed env row =>
    exact callQuietOfAdvance cfg s (.markRelayed env row) poison (fun _ => rfl)

/-! ## The latches -/

/-- No commit reopens a latch, whatever work it commits. -/
theorem stepWithLatches (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) :
    (s.lockedDown = true → (Node.stepWith cfg s env action advance).state.lockedDown = true) ∧
      (s.poisoned = true → (Node.stepWith cfg s env action advance).state.poisoned = true) ∧
      (s.armed = true → (Node.stepWith cfg s env action advance).state.armed = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro entered
    delta Node.stepWith Node.commitLatches
    cases action <;> simp [entered]
  · intro entered
    delta Node.stepWith Node.commitLatches
    cases action <;> simp [entered]
  · intro entered
    delta Node.stepWith Node.commitLatches
    simp [entered]

/-- No call reopens Lockdown, clears poison or disarms the node. -/
theorem callLatches (cfg : Config) (s : NodeState) (call : NodeCall) :
    (s.lockedDown = true → (call.result cfg s).state.lockedDown = true) ∧
      (s.poisoned = true → (call.result cfg s).state.poisoned = true) ∧
      (s.armed = true → (call.result cfg s).state.armed = true) := by
  rw [NodeCall.result_eq]
  exact stepWithLatches cfg s _ _ _

/-- A call that leaves both latches to the guard: every split step, and every full step but the
deadline tick and the poison latch. -/
def NodeCall.latchFree (call : NodeCall) : Prop :=
  call.action ≠ .deadlineTick ∧ call.action ≠ .poisonLatch

/-- A commit copies both latches from the state it started in. Only a deadline tick or a poison
latch moves one, and no work a commit runs can. -/
theorem stepWithLatchFrame (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) (tick : action ≠ .deadlineTick) (poison : action ≠ .poisonLatch) :
    (Node.stepWith cfg s env action advance).state.lockedDown = s.lockedDown ∧
      (Node.stepWith cfg s env action advance).state.poisoned = s.poisoned := by
  cases action
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact absurd rfl tick
    | exact absurd rfl poison

theorem callLatchFrame (cfg : Config) (s : NodeState) (call : NodeCall) (free : call.latchFree) :
    (call.result cfg s).state.lockedDown = s.lockedDown ∧
      (call.result cfg s).state.poisoned = s.poisoned := by
  rw [NodeCall.result_eq]
  exact stepWithLatchFrame cfg s _ _ _ free.1 free.2

/-! ## The single-node laws, for every call -/

/-- `Law2` for every call of the running node under any evidence: neither latch reopens, an
armed node stays armed and authorizes nothing Hot, and a poisoned node emits nothing. -/
theorem callLaw2 (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall) :
    let result := call.result (cfg.withEvidence evidence) s
    (s.lockedDown = true → result.state.lockedDown = true) ∧
    (s.poisoned = true → result.state.poisoned = true) ∧
    (s.armed = true → result.state.armed = true ∧
      ∀ e ∈ result.effects, ∀ c ∈ e.authorizedMember, c.txClass ≠ .hot) ∧
    (s.poisoned = true → result.effects = []) := by
  intro result
  obtain ⟨locked, poisoned, armed⟩ := callLatches (cfg.withEvidence evidence) s call
  refine ⟨locked, poisoned, fun previous => ⟨armed previous, ?_⟩,
    callPoisonQuiet (cfg.withEvidence evidence) s call⟩
  intro e emitted tx authority hot
  obtain ⟨c, _, eq, ready, _, _⟩ := callAuthorityHasOrigin cfg s evidence call e tx emitted authority
  have armedNow : (s.retirementPass (call.env.effective s).preflight).armed = true :=
    (retirementKeepsArm _ _).trans previous
  have role : c.role = .hot := by simpa [Candidate.role, eq] using hot
  rw [armStopsHot _ _ _ c role armedNow] at ready
  contradiction

/-- Every Hot authority and every Hot handoff a call emits is for a resident candidate whose
full Hold has passed on the monotonic clock. -/
theorem callHotEffectsMature (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall)
    (e : Effect) (tx : CheckedTx) (emitted : e ∈ (call.result (cfg.withEvidence evidence) s).effects)
    (authority : tx ∈ e.authorizedMember) (hot : tx.txClass = .hot) :
    ∃ c ∈ s.candidates, c.checked = tx ∧ c.reservedAt ≤ call.env.nowMono ∧
      cfg.policy.hold ≤ call.env.nowMono - c.reservedAt := by
  obtain ⟨c, resident, eq, allowed, _, _⟩ :=
    callAuthorityHasOrigin cfg s evidence call e tx emitted authority
  have role : c.role = .hot := by simpa [Candidate.role, eq] using hot
  exact ⟨c, resident, eq, eligibleHotMature cfg _ (call.env.effective s) c role allowed⟩

/-- `Law4` for every call of the running node under any evidence: an Escape handoff has an
eligible resident candidate behind it, pays the sealed escape descriptor, covers the protected
value and carries a full quorum of distinct signers. -/
theorem callLaw4 (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall) :
    ∀ e ∈ (call.result (cfg.withEvidence evidence) s).effects, ∀ tx ∈ e.escapeHandoff,
      let checked := s.retirementPass call.env.preflight
      let env := call.env.effective s
      (∃ c ∈ s.candidates,
        c.checked = tx.member ∧ c.eligible cfg checked env = true ∧
        match e with
        | .handoff kind _ _ =>
          ∃ ev, ev.exact = tx ∧ c.finalHandoff cfg checked env ev = some kind
        | _ => False) ∧
      cfg.policy.classify tx.member.tx = some .escape ∧
      checked.escapeCoverageOk cfg tx.member env.preflight = true ∧
      tx.quorumOk cfg = true ∧ tx.witnesses.length = tx.member.inputFacts.length ∧
      ∀ row ∈ tx.witnesses, (row.map Share.signer).Nodup ∧ row.length = cfg.policy.threshold := by
  intro e emitted tx escape
  cases e with
  | relay | authority | wirePartial => contradiction
  | handoff kind sent result =>
    cases role : sent.member.txClass <;> simp [Effect.escapeHandoff, role] at escape
    subst tx
    have member : sent.member ∈ (Effect.handoff kind sent result).authorizedMember := rfl
    obtain ⟨c, resident, exactMember, eligible, _, _, ev, permit, exactTx⟩ :=
      callAuthorityHasOrigin cfg s evidence call _ sent.member emitted member
    have escapeRole : c.role = .escape := by simpa [Candidate.role, exactMember] using role
    obtain ⟨dest, quorum, coverage⟩ := escapeFinalChecks _ _ _ c ev kind escapeRole permit
    rw [exactMember] at dest coverage
    rw [exactTx] at quorum
    exact ⟨⟨c, resident, exactMember, eligible, ev, exactTx, permit⟩, dest, coverage,
      quorum, quorumHasDistinctKeys cfg sent quorum⟩

/-- `Law6` for every call of the running node under any evidence: whatever it authorizes or
hands off is an accepted member with valid user signatures, handed off with exactly those. -/
theorem callLaw6 (cfg : Config) {s : NodeState} (reach : Reachable cfg s) (evidence : Evidence)
    (call : NodeCall) :
    ∀ e ∈ (call.result (cfg.withEvidence evidence) s).effects, ∀ tx ∈ e.authorizedMember,
      tx ∈ s.retainedHistory.accepted ∧ tx.userSigOk cfg = true ∧
        match e with
        | .handoff _ sent _ => sent.userWitnesses = tx.userSigs
        | _ => True := by
  intro e emitted tx authority
  obtain ⟨c, _, eq, _, prior, witnesses⟩ :=
    callAuthorityHasOrigin cfg s evidence call e tx emitted authority
  have accepted : tx ∈ s.retainedHistory.accepted := eq ▸ prior
  refine ⟨accepted, reachableVerifiedHistory cfg reach tx accepted, ?_⟩
  cases e with
  | handoff kind sent result => exact witnesses.1
  | relay | authority | wirePartial => trivial

/-- The laws of the full step are the `step` case of the laws for calls. -/
theorem callLawsContainStepLaws (cfg : Config) : Law2 cfg ∧ Law4 cfg ∧ Law6 cfg :=
  ⟨fun entry _ => callLaw2 cfg entry.before cfg.sealedEvidence (.step entry.env entry.action),
    fun entry _ => callLaw4 cfg entry.before cfg.sealedEvidence (.step entry.env entry.action),
    fun entry reach => callLaw6 cfg reach cfg.sealedEvidence (.step entry.env entry.action)⟩

/-- After Lockdown no call authorizes anything but an Escape. -/
theorem callLockdownOnlyEscape (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall)
    (locked : s.lockedDown = true) :
    ∀ e ∈ (call.result (cfg.withEvidence evidence) s).effects, ∀ c ∈ e.authorizedMember,
      c.txClass = .escape := by
  intro e emitted tx authority
  obtain ⟨c, _, eq, ready, _, _⟩ := callAuthorityHasOrigin cfg s evidence call e tx emitted authority
  have lockedNow : (s.retirementPass (call.env.effective s).preflight).lockedDown = true :=
    (retirementKeepsLockdown _ _).trans locked
  rw [← eq]
  cases role : c.role
  · simp [Candidate.eligible, role, lockedNow] at ready
  · exact role
  · simp [Candidate.eligible, role, lockedNow] at ready

/-- Every handoff a locked-down node emits through any call is an Escape that pays the sealed
escape descriptor, covers the protected value and carries a full quorum. -/
theorem callLockdownEscapePaysSealed (cfg : Config) (s : NodeState) (evidence : Evidence)
    (call : NodeCall) (locked : s.lockedDown = true) :
    ∀ e ∈ (call.result (cfg.withEvidence evidence) s).effects, ∀ kind tx outcome,
      e = .handoff kind tx outcome →
      tx.member.txClass = .escape ∧ cfg.policy.classify tx.member.tx = some .escape ∧
        (s.retirementPass call.env.preflight).escapeCoverageOk cfg tx.member call.env.preflight = true ∧
        tx.quorumOk cfg = true := by
  intro e emitted kind tx outcome eq
  subst eq
  have escape := callLockdownOnlyEscape cfg s evidence call locked _ emitted tx.member rfl
  obtain ⟨_, classified, coverage, quorum, _⟩ :=
    callLaw4 cfg s evidence call _ emitted tx (by simp [Effect.escapeHandoff, escape])
  exact ⟨escape, classified, coverage, quorum⟩

/-! ## A peer and the Escape window -/

theorem beginRulingGuard {cfg : Config} {s : NodeState} {env : StepEnv} {token : SpendToken}
    {req : SpendRequest} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (timely : Timely s env bound) : EscapeHeld (s.beginRuling cfg env token req).state c := by
  unfold NodeState.beginRuling NodeState.reserveRuling
  simp only [Id.run]
  split
  · exact shield.guard
  · split
    · exact shield.guard.still (releaseTokenStill _ _)
    · rename_i admitted nonce ok
      have guard := (shield.admission timely ok).1.guard
      repeat' split
      all_goals exact guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem endRulingGuard {cfg : Config} {s : NodeState} {env : StepEnv} {token : SpendToken}
    {req : SpendRequest} {unwind : Bool} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (timely : Timely s env bound) : EscapeHeld (s.endRuling cfg env token req unwind).state c := by
  unfold NodeState.endRuling NodeState.endRulingWith
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact shield.guard
    | exact shield.guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact ruleSpendGuard (shield.still ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (registrationBound _ _ _ timely.water timely.wall timely.registration)

theorem beginRefreshGuard {cfg : Config} {s : NodeState} {env : StepEnv} {owner : SpendToken}
    {req : RefreshRequest} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (timely : Timely s env bound) : EscapeHeld (s.beginRefresh cfg env owner req).state c := by
  unfold NodeState.beginRefresh
  dsimp only
  split
  · exact shield.guard
  · rename_i admitted nonce ok
    have guard := (shield.admission timely ok).1.guard
    repeat' split
    all_goals exact guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem endRefreshGuard {cfg : Config} {s : NodeState} {env : StepEnv} {owner : SpendToken}
    {req : RefreshRequest} {subordinated unwind : Bool} {c : Candidate} {bound : Nat}
    (shield : Shield cfg s c bound) (timely : Timely s env bound) :
    EscapeHeld (s.endRefresh cfg env owner req subordinated unwind).state c := by
  unfold NodeState.endRefresh
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact shield.guard
    | exact shield.guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact registerRefreshGuard (pruneGuard (shield.still ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (registrationBound _ _ _ timely.water timely.wall timely.registration))

theorem completeAlternateGuard {cfg : Config} {s : NodeState} {env : StepEnv} {claim : AlternateClaim}
    {unwind : Bool} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.completeAlternate cfg env claim unwind).state c := by
  unfold NodeState.completeAlternate
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact guard
    | exact guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact finishCarrierReceiptGuard (guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem markRelayedStill (s : NodeState) (row : RelayReservation) : Still s (s.markRelayed row) := by
  unfold NodeState.markRelayed
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem advanceGuard {cfg : Config} {s : NodeState} {env : StepEnv} {call : NodeCall} {c : Candidate}
    {bound : Nat} (peer : call.peer = true) (shield : Shield cfg s c bound)
    (resident : Candidate.find s c.id = some c) (timely : Timely s env bound) :
    EscapeHeld (call.advance cfg s env).state c := by
  cases call with
  | step _ action =>
    cases action with
    | receiveRelay | receivePartial => exact runGuard rfl shield resident timely
    | acquireSpendToken token => exact shield.guard.still (acquireStill cfg s token)
    | releaseSpendToken token => exact shield.guard.still (releaseTokenStill s token)
    | rulingSpend token req phase =>
      cases phase
      · exact beginRulingGuard shield timely
      · exact endRulingGuard shield timely
      · exact endRulingGuard shield timely
    | completeAlternate claim unwind => exact completeAlternateGuard shield.guard
    | _ => simp [NodeCall.peer, Action.channel] at peer
  | channelGuard _ header _ _ =>
    simp only [NodeCall.advance]
    split
    · exact shield.guard.still (checkChannelStill cfg s env header _ ‹_›)
    · exact shield.guard.still (checkChannelErrorStill cfg s env header _ ‹_›)
  | admittedRelay _ header req token stale =>
    cases stale
    · exact receiveRelayGuard (peer := header.peer) (req := req) (token := token) shield timely
    · exact staleRelayGuard (header := header) (req := req) (token := token) shield.guard
  | admittedPartial _ header msg =>
    exact storePartialGuard (peer := header.peer) (msg := msg) shield resident timely.now
  | beginRefresh => exact beginRefreshGuard shield timely
  | endRefresh => exact endRefreshGuard shield timely
  | releaseRelay => exact shield.guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩
  | markRelayed _ row => exact shield.guard.still (markRelayedStill s row)

/-- A peer cannot close the Escape window through any call the running node makes for it
(`NodeCall.peer`): those that take in its message, and those that rule on a Spend or a Refresh it
relayed and commit its acceptance or its refusal. The premises are those of
`peerCannotCloseEscapeWindow`, for the clocks of that one call. -/
theorem peerCallCannotCloseEscapeWindow (cfg : Config) (s : NodeState) (evidence : Evidence)
    (call : NodeCall) (c : Candidate) (slot : SelectedSlot) (bound : Nat)
    (peer : call.peer = true)
    (armed : s.armed = true)
    (resident : Candidate.find s c.id = some c) (escape : c.role = .escape) (opened : c.opened = true)
    (selected : s.selectedSlot c = some slot) (duress : slot.duress = true)
    (water : s.coordHighWater ≤ bound) (wall : call.env.rawWall ≤ bound)
    (registration : ∀ clocks, call.env.registration = some clocks → clocks.rawWall ≤ bound)
    (window : bound ≤ s.overlayDeadline + cfg.policy.slack) (slotOpen : bound ≤ slot.windowClose) :
    let t := (call.result (cfg.withEvidence evidence) s).state
    t.armed = true ∧ ∃ c' ∈ t.candidates, c'.gen = c.gen ∧ c'.checked = c.checked ∧ c'.opened = true ∧
      ∃ slot', t.selectedSlot c' = some slot' ∧ slot'.duress = true := by
  intro t
  rw [escapeSlot s c escape] at selected
  have guard : EscapeHeld s c :=
    ⟨armed, ⟨c, List.mem_of_find?_eq_some resident, rfl, rfl, opened⟩, by simp [selected, duress]⟩
  have shield : Shield (cfg.withEvidence evidence) s c bound :=
    ⟨guard, escape, window, by simp [selected, slotOpen]⟩
  have timely : Timely s (call.env.effective s) bound :=
    ⟨water, Nat.max_le.mpr ⟨water, wall⟩, wall, registration⟩
  have final : EscapeHeld t c := by
    show EscapeHeld (call.result (cfg.withEvidence evidence) s).state c
    rw [NodeCall.result_eq]
    unfold Node.stepWith
    simp only
    refine finishGuard (cfg.withEvidence evidence) s _ call.action _ _ c guard ?_
    split
    · refine guard.still ?_
      split
      · exact releaseTokenStill _ _
      · exact Still.refl s
    · exact advanceGuard peer shield resident timely
  obtain ⟨stillArmed, ⟨c', mem, gen, checked, stillOpen⟩, marked⟩ := final
  refine ⟨stillArmed, c', mem, gen, checked, stillOpen, ?_⟩
  have role : c'.role = .escape := by simpa [Candidate.role, checked] using escape
  have id : c'.id = c.id := by simp [Candidate.id, checked]
  rw [escapeSlot t c' role, id]
  cases found : t.selectedSlots.find? (fun slot => slot.escapeId == c.id) with
  | none => simp [found] at marked
  | some slot' => exact ⟨slot', rfl, by simpa [found] using marked⟩

/-- No direct write drops a selected Escape. The candidate keeps its generation, its checked
member and its opening, and no write touches the arm or the selected slots. -/
theorem writeKeepsEscapeHeld (s : NodeState) (write : NodeWrite) (c : Candidate) (guard : EscapeHeld s c) :
    EscapeHeld (write.apply s) c := by
  have plain : ∀ t : NodeState, t.candidates = s.candidates → t.armed = s.armed →
      t.selectedSlots = s.selectedSlots → EscapeHeld t c :=
    fun t cands armed slots => guard.grow armed slots (fun old mem => cands ▸ mem)
  cases write with
  | bindIntent intent carrier duress pair => exact plain _ rfl rfl rfl
  | partialDispatch entry outcome => exact plain _ rfl rfl rfl
  | latches lockedDown poisoned tick => exact plain _ rfl rfl rfl
  | backendResult effectId result =>
    obtain ⟨journal, kept | ⟨member, marked⟩⟩ := recordBackendResultShape s effectId result
    · have eq : NodeWrite.apply s (.backendResult effectId result) = { s with effectJournal := journal } := kept
      rw [eq]
      exact plain _ rfl rfl rfl
    · have eq : NodeWrite.apply s (.backendResult effectId result) = _ := marked
      rw [eq]
      obtain ⟨armed, ⟨c', mem, gen, checked, opened⟩, slots⟩ := guard
      refine ⟨armed, ⟨if c'.id == member then { c' with wasBroadcast := true } else c', ?_, ?_⟩, slots⟩
      · exact List.mem_map.mpr ⟨c', mem, rfl⟩
      · split
        · exact ⟨gen, checked, opened⟩
        · exact ⟨gen, checked, opened⟩

/-! ## Runs of the node's transitions -/

/-- One transition of the running node: a call under its own evidence, or a direct write. -/
inductive NodeMove where
  | call (evidence : Evidence) (call : NodeCall)
  | write (write : NodeWrite)

def NodeMove.apply (cfg : Config) (s : NodeState) : NodeMove → NodeState
  | .call evidence c => (c.result (cfg.withEvidence evidence) s).state
  | .write w => w.apply s

def NodeMove.admissible (s : NodeState) : NodeMove → Prop
  | .call _ _ => True
  | .write w => w.admissible s

theorem Reachable.move {cfg : Config} {s : NodeState} (reach : Reachable cfg s) (move : NodeMove)
    (admissible : move.admissible s) : Reachable cfg (move.apply cfg s) := by
  cases move with
  | call evidence c => exact reach.call evidence c
  | write w => exact reach.write w admissible

/-- Every transition of the running node only tightens its schedule. -/
theorem moveTightens (cfg : Config) (s : NodeState) (move : NodeMove) :
    Tightens cfg s.sched (move.apply cfg s).sched := by
  cases move with
  | call evidence c => exact callTightens cfg s evidence c
  | write w => exact writeTightens cfg s w

/-- No transition of the running node reopens Lockdown, clears poison or disarms the node. -/
theorem moveLatches (cfg : Config) (s : NodeState) (move : NodeMove) (admissible : move.admissible s) :
    (s.lockedDown = true → (move.apply cfg s).lockedDown = true) ∧
      (s.poisoned = true → (move.apply cfg s).poisoned = true) ∧
      (s.armed = true → (move.apply cfg s).armed = true) := by
  cases move with
  | call evidence c => exact callLatches (cfg.withEvidence evidence) s c
  | write w =>
    obtain ⟨locked, poisoned⟩ := writeLatches s w admissible
    exact ⟨locked, poisoned, fun armed => (writeFrame s w).2.1.trans armed⟩

/-- The state after a run of the node's transitions. -/
def movesFrom (cfg : Config) (s : NodeState) (moves : List NodeMove) : NodeState :=
  moves.foldl (fun state move => move.apply cfg state) s

theorem movesTighten (cfg : Config) (s : NodeState) (moves : List NodeMove) :
    Tightens cfg s.sched (movesFrom cfg s moves).sched := by
  induction moves generalizing s with
  | nil => exact Tightens.refl cfg _
  | cons move rest ih => exact (moveTightens cfg s move).trans (ih _)

/-- A Lockdown that is due stays due through every run of the node's transitions. -/
theorem dueStaysDueByMoves (cfg : Config) (s : NodeState) (moves : List NodeMove)
    (armed : s.armed = true) (due : s.overlayDeadline ≤ s.ratchet) :
    (movesFrom cfg s moves).armed = true ∧
      (movesFrom cfg s moves).overlayDeadline ≤ (movesFrom cfg s moves).ratchet :=
  (movesTighten cfg s moves).due armed due

/-- No run of the node's transitions shortens a Hold: whatever calls and writes follow a
registration, the Hot candidate of that generation is eligible only a full Hold after the
monotonic time it was reserved at. -/
theorem holdNeverShortenedByMoves (cfg : Config) {s : NodeState} (reach : Reachable cfg s)
    (moves : List NodeMove) (c c' : Candidate) (before : c ∈ s.candidates)
    (after : c' ∈ (movesFrom cfg s moves).candidates) (same : c.gen = c'.gen)
    (u : NodeState) (env : StepEnv) (hot : c'.role = .hot) (eligible : c'.eligible cfg u env = true) :
    c.reservedAt ≤ env.nowMono ∧ cfg.policy.hold ≤ env.nowMono - c.reservedAt := by
  obtain ⟨_, _, reserved, _⟩ := Candidate.stampSchedule
    ((movesTighten cfg s moves).resident (reachableGenInv cfg reach) before after same)
  rw [← reserved]
  exact eligibleHotMature cfg u env c' hot eligible

/-! ## The invariants of the running node -/

/-- What the laws read of a state the running node can hold. -/
structure NodeInv (cfg : Config) (s : NodeState) : Prop where
  /-- The ledger's limit is the sealed Hot window. -/
  limit : s.ledger.limit = cfg.policy.hotMaxWindow
  /-- The booked Hot charge is within the sealed window. -/
  charge : LedgerBound cfg s
  /-- A generation names one registration and every withheld share is the node's own. -/
  schedule : GenInv cfg s.sched
  /-- Every accepted member carries valid user signatures. -/
  history : VerifiedHistory cfg s

theorem ledgerBoundOfLimit (cfg : Config) (s : NodeState) (limit : s.ledger.limit = cfg.policy.hotMaxWindow) :
    LedgerBound cfg s := by
  have bound := s.ledger.bound
  rw [limit] at bound
  exact bound

/-- Every transition of the running node keeps its invariants: each call under any evidence and
each direct write. -/
theorem moveKeepsInv (cfg : Config) (s : NodeState) (move : NodeMove) (inv : NodeInv cfg s) :
    NodeInv cfg (move.apply cfg s) := by
  have limit : (move.apply cfg s).ledger.limit = cfg.policy.hotMaxWindow := by
    cases move with
    | call evidence c => exact callLimit cfg s evidence c inv.limit
    | write w => exact (congrArg HotLedger.limit (writeFrame s w).1).trans inv.limit
  refine ⟨limit, ledgerBoundOfLimit cfg _ limit, (moveTightens cfg s move).inv inv.schedule, ?_⟩
  cases move with
  | call evidence c => exact callVerifiedHistory cfg s evidence c inv.history
  | write w => exact writeVerifiedHistory cfg s w inv.history

theorem initialInv (cfg : Config) : NodeInv cfg (Node.initial cfg) :=
  ⟨reachableLimit cfg .initial, ledgerBoundOfLimit cfg _ (reachableLimit cfg .initial),
    reachableGenInv cfg .initial, reachableVerifiedHistory cfg .initial⟩

/-- The invariants hold in every state the running node can hold. -/
theorem reachableInv (cfg : Config) {s : NodeState} (reach : Reachable cfg s) : NodeInv cfg s :=
  ⟨reachableLimit cfg reach, ledgerBoundOfLimit cfg s (reachableLimit cfg reach),
    reachableGenInv cfg reach, reachableVerifiedHistory cfg reach⟩

/-- One transition of the running node from any state it can hold: the next state is one it can
hold and keeps the invariants, no latch reopens, and the schedule only tightens. -/
theorem reachableMoveSafe (cfg : Config) {s : NodeState} (reach : Reachable cfg s) (move : NodeMove)
    (admissible : move.admissible s) :
    Reachable cfg (move.apply cfg s) ∧ NodeInv cfg (move.apply cfg s) ∧
      (s.lockedDown = true → (move.apply cfg s).lockedDown = true) ∧
      (s.poisoned = true → (move.apply cfg s).poisoned = true) ∧
      (s.armed = true → (move.apply cfg s).armed = true) ∧
      Tightens cfg s.sched (move.apply cfg s).sched := by
  obtain ⟨locked, poisoned, armed⟩ := moveLatches cfg s move admissible
  exact ⟨reach.move move admissible, moveKeepsInv cfg s move (reachableInv cfg reach), locked, poisoned,
    armed, moveTightens cfg s move⟩

end S25
