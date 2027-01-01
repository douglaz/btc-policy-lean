prelude
import S25Proofs.Authority

namespace S25

/-- A fee meets the requirement exactly when it does in thousandths of a satoshi, with no rounding. -/
theorem relayFeeMet (rate size fee : Nat) : relayFee rate size ≤ fee ↔ rate * size ≤ 1000 * fee := by
  unfold relayFee
  omega

/-- The sealed floor that the check before the witness asks for holds at every size the finished witness
can have. -/
theorem preWitnessHolds {cfg : Config} {c : CheckedTx} {v : ChainView} (granted : c.preWitnessFee cfg v = true)
    {size : Nat} (bounded : size ≤ c.sizeUpper) : cfg.policy.escapeFloor * size ≤ c.fee := by
  simp only [CheckedTx.preWitnessFee, Bool.and_eq_true, decide_eq_true_eq] at granted
  exact Nat.le_trans (Nat.mul_le_mul_left _ bounded) granted.2

/-- Every check `Candidate.finalHandoff` makes before it offers an export, except the clock. -/
structure ExportReady (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate) (final : FinalEvidence)
    (session : OperatorSession) (operator : EscapeOperator) : Prop where
  role : c.role = .escape
  classified : cfg.policy.classify c.checked.tx = some .escape
  quorum : final.exact.quorumOk cfg = true
  covered : s.escapeCoverageOk cfg c.checked env.preflight = true
  floor : cfg.policy.escapeFloor * final.size ≤ c.checked.fee
  notStandalone : final.standaloneAccepted = false
  belowFloor : final.belowFloor = true
  spendable : final.spendableEscapeOutput = true
  preWitness : (env.preflight.preWitness == some ⟨c.gen, c.checked, env.preflight.stamp⟩) = true
  packageChecked : env.preflight.packageChecked = true
  belowRate : env.preflight.standaloneRate.any (fun rate => c.checked.fee < relayFee rate final.size) = true
  present : env.preflight.operator = some session
  provisioned : cfg.policy.escapeOperator = some operator
  vault : session.wallet = cfg.policy.wallet
  authenticated : session.authenticated = true
  authorized : session.authorized = true
  bound : session.bound operator c.checked.txid = true

theorem boundIff (session : OperatorSession) (operator : EscapeOperator) (parent : Digest) :
    session.bound operator parent = true ↔
      session.recipient = operator.recipient ∧ session.parent = parent ∧ session.link = operator.link := by
  simp only [OperatorSession.bound, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- An export is offered only to a session that is present, authenticated and authorized, whose
proof names this vault, the provisioned recipient and this parent on the provisioned link, and
only strictly past the delivery horizon. -/
theorem exportBound (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate) (final : FinalEvidence)
    (recipient : Nat) (released : c.finalHandoff cfg s env final = some (.exportParent recipient)) :
    ∃ session operator, env.preflight.operator = some session ∧ cfg.policy.escapeOperator = some operator ∧
      recipient = operator.recipient ∧ session.recipient = operator.recipient ∧
      session.wallet = cfg.policy.wallet ∧ session.parent = c.checked.txid ∧ session.link = operator.link ∧
      session.authenticated = true ∧ session.authorized = true ∧
      s.overlayDeadline + cfg.policy.deliveryHorizon < env.nowEff := by
  unfold Candidate.finalHandoff at released
  dsimp only at released
  split at released
  · split at released <;> simp at released
  · split at released <;> simp at released
  · split at released
    · contradiction
    · split at released
      · simp at released
      · cases present : env.preflight.operator with
        | none => simp [present] at released
        | some session =>
          cases provisioned : cfg.policy.escapeOperator with
          | none => simp [present, provisioned] at released
          | some operator =>
            simp only [present, provisioned, Option.bind_eq_bind, Option.bind_some] at released
            split at released
            · rename_i checks
              simp only [NodeState.pastHorizon, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, boundIff] at checks
              obtain ⟨⟨⟨⟨⟨_, vault⟩, authenticated⟩, authorized⟩, named, parent, link⟩, late⟩ := checks
              cases released
              exact ⟨session, operator, rfl, rfl, named, named, vault, parent, link, authenticated, authorized, late⟩
            · contradiction

/-- With every other check in place, the export is offered exactly when the clock is strictly past
the delivery horizon. -/
theorem exportOffered {cfg : Config} {s : NodeState} {env : StepEnv} {c : Candidate} {final : FinalEvidence}
    {session : OperatorSession} {operator : EscapeOperator} (ready : ExportReady cfg s env c final session operator) :
    c.finalHandoff cfg s env final = some (.exportParent operator.recipient) ↔
      s.overlayDeadline + cfg.policy.deliveryHorizon < env.nowEff := by
  constructor
  · intro released
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, late⟩ := exportBound cfg s env c final _ released
    exact late
  · intro late
    have named := (boundIff session operator c.checked.txid).1 ready.bound
    have floor : ¬ c.checked.fee < cfg.policy.escapeFloor * final.size := Nat.not_lt.2 ready.floor
    simp [Candidate.finalHandoff, NodeState.pastHorizon, ready.role, ready.classified, ready.quorum, ready.covered, floor,
      ready.notStandalone, ready.belowFloor, ready.spendable, ready.preWitness, ready.packageChecked,
      ready.belowRate, ready.present, ready.provisioned, ready.vault, ready.authenticated, ready.authorized,
      ready.bound, late, named.1]

/-- An eligible Escape sits inside its fire window. -/
theorem escapeWindow (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (escape : c.role = .escape) (eligible : c.eligible cfg s env = true) :
    s.overlayDeadline ≤ env.nowEff ∧ env.nowEff ≤ s.overlayDeadline + cfg.policy.slack := by
  simp [Candidate.eligible, escape, Bool.and_eq_true] at eligible
  exact ⟨eligible.2.1.2, eligible.2.2⟩

/-- A node provisioned with an escape operator has a delivery horizon strictly inside its combine
slack: `Policy.valid` refuses any other. -/
theorem exportWindowOpen (cfg : Config) (operator : EscapeOperator)
    (provisioned : cfg.policy.escapeOperator = some operator) :
    cfg.policy.deliveryHorizon < cfg.policy.slack := by
  have valid := cfg.valid
  simp only [Policy.valid, decide_eq_true_eq, provisioned] at valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, window, _⟩ := valid
  rcases window with none | open_
  · contradiction
  · exact open_

/-- For an opened, armed, duress-selected Escape on a node that is not poisoned, with every check
but the clock in place: the node may export at exactly the seconds of
`(T + delivery horizon, T + combine slack]`. -/
theorem exportLive {cfg : Config} {s : NodeState} {env : StepEnv} {c : Candidate} {final : FinalEvidence}
    {session : OperatorSession} {operator : EscapeOperator} (ready : ExportReady cfg s env c final session operator)
    (opened : c.opened = true) (healthy : s.poisoned = false) (armed : s.armed = true)
    (selected : (s.selectedSlot c).any SelectedSlot.duress = true) :
    (c.eligible cfg s env = true ∧ c.finalHandoff cfg s env final = some (.exportParent operator.recipient)) ↔
      (s.overlayDeadline + cfg.policy.deliveryHorizon < env.nowEff ∧
        env.nowEff ≤ s.overlayDeadline + cfg.policy.slack) := by
  rw [exportOffered ready]
  constructor
  · rintro ⟨eligible, late⟩
    exact ⟨late, (escapeWindow cfg s env c ready.role eligible).2⟩
  · rintro ⟨late, inside⟩
    refine ⟨?_, late⟩
    have started : s.overlayDeadline ≤ env.nowEff := by omega
    simp [Candidate.eligible, ready.role, opened, healthy, armed, selected, started, inside]

/-- That interval is never empty on a provisioned node: its first second is one past the horizon. -/
theorem exportInstant (cfg : Config) (operator : EscapeOperator)
    (provisioned : cfg.policy.escapeOperator = some operator) (T : Nat) :
    T + cfg.policy.deliveryHorizon < T + cfg.policy.deliveryHorizon + 1 ∧
      T + cfg.policy.deliveryHorizon + 1 ≤ T + cfg.policy.slack := by
  have window := exportWindowOpen cfg operator provisioned
  omega

/-- At the default node-local timings the interval is `(T + 60, T + 180]`: under the premises of
`exportLive` the node may export at each of its seconds, and at no second at or before the horizon. -/
theorem defaultExportLive {cfg : Config} {s : NodeState} {env : StepEnv} {c : Candidate} {final : FinalEvidence}
    {session : OperatorSession} {operator : EscapeOperator} (ready : ExportReady cfg s env c final session operator)
    (opened : c.opened = true) (healthy : s.poisoned = false) (armed : s.armed = true)
    (selected : (s.selectedSlot c).any SelectedSlot.duress = true)
    (slack : cfg.policy.slack = Figures.defaultCombineSlack)
    (horizon : cfg.policy.deliveryHorizon = Figures.defaultDeliveryHorizon) :
    ((c.eligible cfg s env = true ∧ c.finalHandoff cfg s env final = some (.exportParent operator.recipient)) ↔
      (s.overlayDeadline + Figures.defaultDeliveryHorizon < env.nowEff ∧
        env.nowEff ≤ s.overlayDeadline + Figures.defaultCombineSlack)) ∧
    ∀ recipient, env.nowEff ≤ s.overlayDeadline + Figures.defaultDeliveryHorizon →
      c.finalHandoff cfg s env final ≠ some (.exportParent recipient) := by
  refine ⟨by rw [← slack, ← horizon]; exact exportLive ready opened healthy armed selected, ?_⟩
  intro recipient early released
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, late⟩ := exportBound cfg s env c final recipient released
  rw [horizon] at late
  omega

theorem retirementKeepsDeadline (s : NodeState) (view : ChainView) :
    (s.retirementPass view).overlayDeadline = s.overlayDeadline := by
  simp only [NodeState.retirementPass]
  split <;> rfl

/-- Every export a node step emits, from any state, falls strictly past the delivery horizon and
at or before the end of the combine slack, and goes to a present, authenticated, authorized
session whose proof names this vault, the provisioned recipient and the exported parent on the
provisioned link. -/
theorem exportedInWindow (cfg : Config) (entry : Attempt) (recipient : Nat) (tx : Finalized)
    (outcome : BackendResult)
    (emitted : Effect.handoff (.exportParent recipient) tx outcome ∈ (entry.result cfg).effects) :
    let env := entry.env.effective entry.before
    (entry.before.overlayDeadline + cfg.policy.deliveryHorizon < env.nowEff ∧
      env.nowEff ≤ entry.before.overlayDeadline + cfg.policy.slack) ∧
    ∃ session operator, env.preflight.operator = some session ∧ cfg.policy.escapeOperator = some operator ∧
      recipient = operator.recipient ∧ session.recipient = operator.recipient ∧
      session.wallet = cfg.policy.wallet ∧ session.parent = tx.member.txid ∧ session.link = operator.link ∧
      session.authenticated = true ∧ session.authorized = true := by
  intro env
  obtain ⟨c, _, exactMember, eligible, _, _, ev, permit, _⟩ :=
    stepAuthorityHasOrigin cfg entry.before entry.env entry.action _ tx.member emitted rfl
  obtain ⟨session, operator, present, provisioned, named, same, vault, parent, link, authenticated, authorized, late⟩ :=
    exportBound cfg _ env c ev recipient permit
  have escape : c.role = .escape := by
    cases role : c.role
    · simp [Candidate.finalHandoff, role] at permit
    · rfl
    · simp [Candidate.finalHandoff, role] at permit
  have window := escapeWindow cfg _ env c escape eligible
  rw [retirementKeepsDeadline] at late window
  exact ⟨⟨late, window.2⟩, session, operator, present, provisioned, named, same, vault,
    exactMember ▸ parent, link, authenticated, authorized⟩

end S25
