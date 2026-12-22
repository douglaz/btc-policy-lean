prelude
import S25Proofs.ThresholdLaw

namespace S25

/-- Reservations use the monotonic sample. Expiry uses the raw wall sample. -/
abbrev Wall := Clocks

def activeHot (policy : Policy) (now : Wall) (r : Reservation) : Bool :=
  trailingCharge policy.hotWindow now.nowMono r.member r &&
    (r.exposed || now.rawWall ≤ r.expiry)

def activeSpend (p : Policy) (now : Wall) (rows : List Reservation) : Nat :=
  ledgerCharge (rows.filter (activeHot p now))

def remainingHotBudget (policy : Policy) (st : NodeState) (now : Wall) : Nat :=
  policy.hotMaxWindow - activeSpend policy now st.hotLedger

/-- Only expired, unexposed reservations may disappear on eviction. -/
theorem refund_active (p : Policy) (now : Wall) (s : NodeState) (raw : Nat)
    (time : raw ≤ now.rawWall) :
    activeSpend p now (s.refund raw).hotLedger = activeSpend p now s.hotLedger := by
  unfold activeSpend NodeState.hotLedger NodeState.refund HotLedger.filter
  simp only [List.filter_filter]
  congr 2
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, activeHot]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rcases h.2 with yes | valid
  · exact .inl (.inl yes)
  · exact .inr (Nat.le_trans time valid)

theorem expose_active (p : Policy) (now : Wall) (rows : List Reservation) (id : Digest) :
    activeSpend p now rows ≤ activeSpend p now (rows.map (·.withExposure id)) := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    simp only [activeSpend, ledgerCharge, List.map_cons, List.filter_cons] at ih ⊢
    have same : (r.withExposure id).charge = r.charge := by unfold Reservation.withExposure; split <;> rfl
    have kept : activeHot p now r = true → activeHot p now (r.withExposure id) = true := by
      unfold Reservation.withExposure
      split
      · simp only [activeHot, trailingCharge, Bool.true_or, Bool.and_true]
        simp only [Bool.and_eq_true]
        exact And.left
      · exact fun h => h
    split <;> split
    · simp only [List.map_cons, List.sum_cons, same]; omega
    · exact False.elim (‹¬_› (kept ‹_›))
    · simp only [List.map_cons, List.sum_cons, same]; omega
    · exact ih

/-- All actions that reconcile chain presence, prune or evict a candidate, or
    recheck chain evidence at release. New request admission is separate. -/
def chainUpdate : Action → Prop
  | .observeSettlement .. | .recordAlert .. | .prunePass | .receivePartial ..
  | .authorizePartial .. | .handoffEffect .. | .proposeAssemble .. | .deadlineTick => True
  | _ => False

theorem appendAlertLedger (cfg : Config) (s : NodeState) (event : Alert) :
    (s.appendAlert cfg event).ledger = s.ledger := by
  unfold NodeState.appendAlert NodeState.appendAlertWith
  split <;> rfl

theorem recordWatchLedger (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx)
    (point : Outpoint) (script : Bytes) : (s.recordWatch cfg env v point script).state.ledger = s.ledger := by
  unfold NodeState.recordWatch
  simp only
  repeat' split
  all_goals first | rfl | exact appendAlertLedger cfg s _

theorem checkChannelLedger (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (next : NodeState) (ok : s.checkChannel cfg env h = .ok next) : next.ledger = s.ledger := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

theorem checkChannelErrorLedger (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (t : Transition Empty) (failed : s.checkChannel cfg env h = .error t) :
    t.state.ledger = s.ledger := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at failed
  dsimp only at failed
  repeat' (split at failed <;> try contradiction)
  all_goals first
    | (cases failed; rfl)
    | (cases failed
       unfold NodeState.recordStaleWith
       simp only
       repeat' split
       all_goals first | rfl | exact appendAlertLedger cfg _ _)

set_option maxHeartbeats 800000 in
theorem chain_active (cfg : Config) (s : NodeState) (env : StepEnv) (a : Action)
    (kind : chainUpdate a) (now : Wall) (time : env.rawWall ≤ now.rawWall) :
    activeSpend cfg.policy now s.hotLedger ≤ activeSpend cfg.policy now (Node.run cfg s env a).state.hotLedger := by
  have retire : (s.retirementPass env.preflight).ledger = s.ledger := by
    unfold NodeState.retirementPass
    split <;> rfl
  cases a <;> try contradiction
  case deadlineTick => exact Nat.le_refl _
  case observeSettlement =>
    simp only [Node.run, Transition.withoutEffects, NodeState.settle]
    split <;> exact Nat.le_refl _
  case recordAlert =>
    simp only [Node.run, Transition.withoutEffects, NodeState.hotLedger, recordWatchLedger, Nat.le_refl]
  case prunePass =>
    simp only [Node.run, NodeState.prune]
    rw [refund_active _ _ _ _ time]
    change _ ≤ activeSpend _ _ (s.retirementPass env.preflight).ledger.rows
    rw [retire]
    exact Nat.le_refl _
  case receivePartial header msg =>
    simp only [Node.run]
    split
    · rename_i next ok
      have keep := checkChannelLedger cfg s env header next ok
      unfold NodeState.storePartial
      simp only [Id.run]
      repeat' split
      all_goals simp only [idPure, idBind, Transition.withoutEffects, NodeState.evict, refuseState]
      all_goals try rw [refund_active _ _ _ _ time]
      all_goals simp only [NodeState.hotLedger, NodeState.updateCandidate, keep, Nat.le_refl]
    · simp only [Transition.withoutEffects, NodeState.hotLedger,
        checkChannelErrorLedger cfg s env header _ ‹_›, Nat.le_refl]
  case proposeAssemble =>
    simp only [Node.run, NodeState.propose, Id.run]
    repeat' split
    all_goals exact Nat.le_refl _
  case authorizePartial =>
    simp only [Node.run, NodeState.authorize, NodeState.commitPartialAuthority, Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, Transition.mapEffects, refuseState, NodeState.hotLedger, retire,
      NodeState.markExposed, HotLedger.markExposed]
    all_goals first | exact Nat.le_refl _ | exact expose_active _ _ _ _
  case handoffEffect =>
    simp only [Node.run, NodeState.handoff, Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, Transition.mapEffects, refuseState, NodeState.hotLedger, retire,
      NodeState.updateCandidate, NodeState.markExposed, HotLedger.markExposed]
    all_goals first | exact Nat.le_refl _ | exact expose_active _ _ _ _

theorem reorg_never_amplifies_hot_velocity (cfg : Config) (st : NodeState) (env : StepEnv)
    (action : Action) (kind : chainUpdate action) (now : Wall) (time : env.rawWall ≤ now.rawWall) :
    remainingHotBudget cfg.policy (Node.step cfg st env action).state now ≤
      remainingHotBudget cfg.policy st now := by
  apply Nat.sub_le_sub_left
  have finish (t : Transition Effect) (h : activeSpend cfg.policy now st.hotLedger ≤
      activeSpend cfg.policy now t.state.hotLedger) :
      activeSpend cfg.policy now st.hotLedger ≤
        activeSpend cfg.policy now (Node.commitLedger cfg st t).state.hotLedger := by
    unfold Node.commitLedger
    split
    · exact h
    · exact Nat.le_refl _
  delta Node.step Node.stepWith Node.commitLatches
  simp only [NodeState.hotLedger, failedRelayKeepsLedger]
  apply finish
  split
  · split <;> exact Nat.le_refl _
  · exact chain_active cfg st (env.effective st) action kind now time

end S25
