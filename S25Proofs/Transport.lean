prelude
import S25Proofs.SilenceLaw

namespace S25

/-- What an admitted link is: loopback where the manifest pins loopback endpoints, or TLS ending at
an endpoint pinned for this node with a certificate bound to the sender's sealed channel key. -/
theorem admittedLinkPinned (p : Policy) (self sender : NodeId) (link : Link)
    (admitted : p.admitsLink self sender link = true) :
    (link = .loopback ∧ p.transport = .loopback) ∨
      ∃ endpoint key pins, link = .mutualTls endpoint key ∧ p.transport = .routable pins ∧
        (∃ pin ∈ pins, pin.node = self ∧ endpoint ∈ pin.endpoints) ∧
        ∃ pin ∈ pins, pin.node = sender ∧ pin.channelKey = key := by
  simp only [Policy.admitsLink, Bool.and_eq_true] at admitted
  obtain ⟨pinned, bound⟩ := admitted
  cases link with
  | loopback =>
    left
    simp only [Policy.pinsLink, decide_eq_true_eq] at pinned
    exact ⟨rfl, pinned⟩
  | mutualTls endpoint key =>
    right
    cases form : p.transport with
    | loopback => simp [Policy.pinsLink, form] at pinned
    | routable pins =>
      simp only [Policy.pinsLink, form, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
        List.contains_iff_mem] at pinned
      simp only [Policy.bindsSender, form, Transport.pinned, Bool.and_eq_true, List.any_eq_true,
        beq_iff_eq] at bound
      exact ⟨endpoint, key, pins, rfl, rfl, pinned.1, bound⟩

/-- Every commit keeps the ledger's limit at the sealed window, whatever work it commits. -/
theorem stepWithLimit (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) (limit : s.ledger.limit = cfg.policy.hotMaxWindow) :
    (Node.stepWith cfg s env action advance).state.ledger.limit = cfg.policy.hotMaxWindow := by
  have keep : ∀ t : Transition Effect, (Node.commitLedger cfg s t).state.ledger.limit = cfg.policy.hotMaxWindow := by
    intro t
    unfold Node.commitLedger
    split
    · assumption
    · exact limit
  change (Node.commitLatches s ((Node.commitLedger cfg s _).state.retainFailedRelay _ _) _ action).ledger.limit = _
  rw [show ∀ (n : NodeState) e, (Node.commitLatches s n e action).ledger = n.ledger from fun _ _ => rfl,
    (retainFailedRelayPin _ _ _).limit]
  exact keep _

theorem callLimit (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall)
    (limit : s.ledger.limit = cfg.policy.hotMaxWindow) :
    (call.result (cfg.withEvidence evidence) s).state.ledger.limit = cfg.policy.hotMaxWindow := by
  rw [NodeCall.result_eq]
  exact stepWithLimit (cfg.withEvidence evidence) s _ _ _ limit

theorem reachableLimit (cfg : Config) {s : NodeState} (reach : Reachable cfg s) :
    s.ledger.limit = cfg.policy.hotMaxWindow := by
  induction reach with
  | initial => rfl
  | call _ evidence call ih => exact callLimit cfg _ evidence call ih
  | write _ write _ ih => exact (congrArg HotLedger.limit (writeFrame _ write).1).trans ih

/-- A channel message on a connection whose handshake the manifest does not pin is dropped
whole. The state keeps everything but the channel permit the request held, which is returned. No
effect is emitted, and the observation is a dropped connection: status 0 and no public effect.
From a reachable state its body is the drop itself. -/
theorem linkRefusedInert (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (refused : action.linkRefused cfg.policy cfg.member.node env.link = true) :
    (Node.step cfg s env action).state = { s with inFlightTokens := action.finishedChannelTokens s } ∧
      (Node.step cfg s env action).effects = [] ∧ (Node.step cfg s env action).obs.status = 0 ∧
      (Node.step cfg s env action).obs.effects = [] ∧
      (Reachable cfg s → (Node.step cfg s env action).obs.body = .reply .drop) := by
  have channel : action.channel = true := by
    simp only [Action.linkRefused, Bool.and_eq_true] at refused
    exact refused.1
  have link : (env.effective s).link = env.link := rfl
  have quiet : ∀ e : StepEnv, s.retainFailedRelay e [] = s := by
    intro e
    unfold NodeState.retainFailedRelay
    split <;> rfl
  have kept : (Node.commitLedger cfg s (⟨s, .drop, []⟩ : Transition Effect)).state = s ∧
      (Node.commitLedger cfg s (⟨s, .drop, []⟩ : Transition Effect)).effects = [] := by
    unfold Node.commitLedger
    split <;> exact ⟨rfl, rfl⟩
  have answered : Reachable cfg s →
      (Node.commitLedger cfg s (⟨s, .drop, []⟩ : Transition Effect)).reply = .drop := by
    intro reach
    simp only [Node.commitLedger, reachableLimit cfg reach, ite_true]
  cases action <;> simp [Action.channel] at channel
  all_goals
    unfold Node.step Node.stepWith
    simp only [link, refused, ite_true]
    rw [kept.1, kept.2, quiet]
    refine ⟨?_, rfl, trivial, rfl, ?_⟩
    · unfold Node.commitLatches
      simp only [Bool.or_self]
    · intro reach
      rw [answered reach]
      rfl

/-- An envelope whose sender the connection's certificate is not bound to fails the envelope
checks at or before the sender check, leaving the state as it was. -/
theorem unboundEnvelopeRefused (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (unbound : cfg.policy.bindsSender h.peer env.link = false) :
    ∃ reason, s.checkChannel cfg env h = .error (.refuse s reason) ∧
      ((Transition.refuse s reason : Transition Empty).reply == .refused .channelStale) = false := by
  have refused : ∃ reason, h.envelopeRefusal cfg env.link = some reason ∧
      ((Transition.refuse s reason : Transition Empty).reply == .refused .channelStale) = false := by
    unfold ChannelHeader.envelopeRefusal
    simp only [unbound, Bool.not_false, Bool.or_true, ite_true]
    repeat' split
    all_goals exact ⟨_, rfl, rfl⟩
  obtain ⟨reason, found, other⟩ := refused
  refine ⟨reason, ?_, other⟩
  unfold NodeState.checkChannel
  rw [found]

/-- A step whose work leaves the state alone and emits nothing leaves the node as it was, but for
the channel permit a relay returns. -/
theorem stepWithInert (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) (channel : action.channel = true)
    (idle : (advance (env.effective s)).state = s ∧ (advance (env.effective s)).effects = []) :
    (Node.stepWith cfg s env action advance).state =
        { s with inFlightTokens := action.finishedChannelTokens s } ∧
      (Node.stepWith cfg s env action advance).effects = [] ∧
      (Node.stepWith cfg s env action advance).obs.effects = [] := by
  have quiet : ∀ e : StepEnv, s.retainFailedRelay e [] = s := by
    intro e
    unfold NodeState.retainFailedRelay
    split <;> rfl
  have kept : ∀ t : Transition Effect, t.state = s → t.effects = [] →
      (Node.commitLedger cfg s t).state = s ∧ (Node.commitLedger cfg s t).effects = [] := by
    intro t same none
    unfold Node.commitLedger
    split
    · exact ⟨same, none⟩
    · exact ⟨rfl, rfl⟩
  have answered : ∀ reply, (Node.commitLedger cfg s (⟨s, reply, []⟩ : Transition Effect)).state = s ∧
      (Node.commitLedger cfg s (⟨s, reply, []⟩ : Transition Effect)).effects = [] :=
    fun _ => kept _ rfl rfl
  have advanced := kept _ idle.1 idle.2
  cases action <;> simp [Action.channel] at channel
  all_goals
    unfold Node.stepWith
    dsimp only
    repeat' split
    all_goals
      first
        | rw [(answered _).1, (answered _).2, quiet]
        | rw [advanced.1, advanced.2, quiet]
      refine ⟨?_, rfl, rfl⟩
      unfold Node.commitLatches
      simp only [Bool.or_self]

/-- A relay or a partial on a link the manifest refuses for the envelope's sender changes
nothing but the returned channel permit and emits nothing, on a poisoned node and under every
framing outcome too. -/
theorem unadmittedChannelInert (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (sender : NodeId) (names : action.sender = some sender)
    (unadmitted : cfg.policy.admitsLink cfg.member.node sender env.link = false) :
    (Node.step cfg s env action).state = { s with inFlightTokens := action.finishedChannelTokens s } ∧
      (Node.step cfg s env action).effects = [] ∧ (Node.step cfg s env action).obs.effects = [] := by
  cases pinned : cfg.policy.pinsLink cfg.member.node env.link
  · have refused : action.linkRefused cfg.policy cfg.member.node env.link = true := by
      cases action <;> simp [Action.sender] at names <;> simp [Action.linkRefused, Action.channel, pinned]
    obtain ⟨state, effects, _, hidden, _⟩ := linkRefusedInert cfg s env action refused
    exact ⟨state, effects, hidden⟩
  · have unbound : cfg.policy.bindsSender sender env.link = false := by
      simpa [Policy.admitsLink, pinned] using unadmitted
    cases action <;> simp [Action.sender] at names
    all_goals
      subst names
      unfold Node.step
      apply stepWithInert _ _ _ _ _ rfl
      have unbound : cfg.policy.bindsSender _ (env.effective s).link = false := unbound
      obtain ⟨reason, refused, other⟩ := unboundEnvelopeRefused cfg s (env.effective s) _ unbound
      simp only [Node.run, Node.runRelay, refused, other, Bool.false_eq_true, ite_false]
      exact ⟨rfl, rfl⟩

/-- A relay or a partial that emits an effect, or changes anything but the returned channel
permit, arrived on a link the manifest admits for the envelope's sender. -/
theorem channelAdmissionBound (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (sender : NodeId) (names : action.sender = some sender)
    (admitted : (Node.step cfg s env action).effects ≠ [] ∨
      (Node.step cfg s env action).state ≠ { s with inFlightTokens := action.finishedChannelTokens s }) :
    (env.link = .loopback ∧ cfg.policy.transport = .loopback) ∨
      ∃ endpoint key pins, env.link = .mutualTls endpoint key ∧ cfg.policy.transport = .routable pins ∧
        (∃ pin ∈ pins, pin.node = cfg.member.node ∧ endpoint ∈ pin.endpoints) ∧
        ∃ pin ∈ pins, pin.node = sender ∧ pin.channelKey = key := by
  apply admittedLinkPinned
  cases allowed : cfg.policy.admitsLink cfg.member.node sender env.link
  · obtain ⟨state, effects, _⟩ := unadmittedChannelInert cfg s env action sender names allowed
    rcases admitted with emitted | changed
    · exact absurd effects emitted
    · exact absurd state changed
  · rfl

end S25
