prelude
import S25Proofs.Silence

namespace S25

theorem registerSpendTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (req : SpendRequest) {il ir : HolderIntent} (same : il.erase = ir.erase) (hot escape : CheckedTx)
    (charges : List Reservation) {tl tr : Nat}
    (belowL : Below (l.registerSpend cfg env req il hot escape charges).state tl)
    (belowR : Below (r.registerSpend cfg env req ir hot escape charges).state tr) :
    TwinT cfg (l.registerSpend cfg env req il hot escape charges) (r.registerSpend cfg env req ir hot escape charges) := by
  have base := twin.withPins
  generalize hL : l.registerSpend cfg env req il hot escape charges = A at belowL ⊢
  generalize hR : r.registerSpend cfg env req ir hot escape charges = B at belowR ⊢
  rw [NodeState.eraseEq twin.erase, HolderIntent.eraseEq same] at hL
  have same : ({ ir with localDuress := il.localDuress } : HolderIntent).erase = ir.erase := rfl
  unfold NodeState.registerSpend at hL hR
  -- As hypotheses, so that `simp` rewrites a condition and its `Decidable` instance together.
  have pair := @NodeState.pair.eq_1
  have find := @Candidate.find.eq_1
  have room := @NodeState.candidateRoom.eq_1
  simp only [Id.run, idPure, pair, find, room] at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | exact publishSpendTwin base req same _ _ _
    | exact publishSpendTwin (reserveSlotTwin base _ _) req same _ _ _
    | (refine publishSpendTwin ?_ req (HolderIntent.eraseAccepted same) _ _ _
       refine scheduleTwin ?_ _ _ (Below.ofPin (publishSpendPin _ _ _ _ _ _ _) belowL)
         (Below.ofPin (publishSpendPin _ _ _ _ _ _ _) belowR)
       first
         | exact addReplayTwin base _ _ _
         | refine addReplayTwin (reserveSlotTwin (retainMembersTwin ?_ _) _ _) _ _ _
           exact base.update rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem evaluatedTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (key : ReplayKey) :
    Twin cfg (l.evaluated key cfg.policy.members.length) (r.evaluated key cfg.policy.members.length) := by
  unfold NodeState.evaluated
  have same : l.retainedHistory = r.retainedHistory := twin.field NodeState.retainedHistory (fun _ => rfl)
  rw [same]
  split
  · exact twin
  · exact twin.update (congrArg (fun e : NodeState => ({ e with retainedHistory := r.retainedHistory.charge key cfg.policy.members.length } : NodeState)) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl

theorem evaluatedPins (y : NodeState) (a : Bool) (d : Nat) (sl : List SelectedSlot) (it : List HolderIntent)
    (key : ReplayKey) (peers : Nat) :
    ({ y with armed := a, overlayDeadline := d, selectedSlots := sl, intents := it } : NodeState).evaluated key peers =
      { y.evaluated key peers with armed := a, overlayDeadline := d, selectedSlots := sl, intents := it } := by
  unfold NodeState.evaluated
  simp only
  split <;> rfl

theorem freshSpendTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (req : SpendRequest) {il ir : HolderIntent} (same : il.erase = ir.erase)
    (pruneL : Below l env.nowEff) (pruneR : Below r env.nowEff) {tl tr : Nat}
    (belowL : Below (l.freshSpend cfg env req il).state tl) (belowR : Below (r.freshSpend cfg env req ir).state tr) :
    TwinT cfg (l.freshSpend cfg env req il) (r.freshSpend cfg env req ir) := by
  have base := twin.withPins
  have pruneL : Below { r with
      armed := l.armed
      overlayDeadline := l.overlayDeadline
      selectedSlots := l.selectedSlots
      intents := l.intents } env.nowEff := NodeState.eraseEq twin.erase ▸ pruneL
  have pruned := pruneTwin base env pruneL pruneR
  have prunedBase := pruned.withPins
  have evaluatedBase := fun key => by simpa only [evaluatedPins] using evaluatedTwin prunedBase key
  generalize hL : l.freshSpend cfg env req il = A at belowL ⊢
  generalize hR : r.freshSpend cfg env req ir = B at belowR ⊢
  unfold NodeState.freshSpend at hL hR
  rw [NodeState.eraseEq twin.erase, HolderIntent.eraseEq same] at hL
  rw [NodeState.eraseEq pruned.erase] at hL
  have same : ({ ir with localDuress := il.localDuress } : HolderIntent).erase = ir.erase := rfl
  simp only [Id.run, idPure, NodeState.cachedRefusal, NodeState.historyRoom, NodeState.evaluationFootprint, evaluatedPins,
    NodeState.remainingCharges, NodeState.hotLedger] at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | (refine registerSpendTwin ?_ env req ?_ _ _ _ belowL belowR
       · first | exact prunedBase | exact evaluatedBase _
       · rfl)
    | (refine publishSpendTwin ?_ req ?_ _ _ _
       · first
           | exact base
           | exact prunedBase
           | exact evaluatedBase _
           | exact reserveSlotTwin prunedBase _ _
           | exact reserveSlotTwin (evaluatedBase _) _ _
           | exact addReplayTwin prunedBase _ _ _
           | exact addReplayTwin (evaluatedBase _) _ _ _
       · rfl)

theorem Below.back {cfg : Config} {s t : NodeState} {now : Nat} (step : Steady cfg s t) (below : Below t now) :
    Below s now := by
  intro armed
  have lower := step.lower below armed
  have := below (step.armed armed)
  have := step.ratchet
  omega

theorem Below.earlier {s : NodeState} {now later : Nat} (below : Below s later) (le : now ≤ later) : Below s now := by
  intro armed
  have := below armed
  omega

def Config.withPin (cfg : Config) (pin : Bytes → PinVerdict) : Config :=
  { cfg with crypto := { cfg.crypto with pinVerdict := pin } }

theorem ordinaryPinTwin.eq {cl cr : Config} (twin : ordinaryPinTwin cl cr) :
    cl = cr.withPin cl.crypto.pinVerdict := by
  obtain ⟨policy, member, limits, commit, txid, userHash, message, user, share, sign, coord, carrier, tag, claim, _⟩ := twin
  cases cl with
  | mk p m lim crypto valid membership =>
    cases cr
    cases crypto
    simp only at policy member limits commit txid userHash message user share sign coord carrier tag claim
    subst policy member limits commit txid userHash message user share sign coord carrier tag claim
    rfl

theorem ordinaryPinTwin.invalid {cl cr : Config} (twin : ordinaryPinTwin cl cr) (pin : Bytes) :
    (cl.crypto.pinVerdict pin == .invalid) = (cr.crypto.pinVerdict pin == .invalid) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := twin
  have := (verdict pin).1
  cases a : cl.crypto.pinVerdict pin <;> cases b : cr.crypto.pinVerdict pin <;> simp_all <;> rfl

theorem publishSpendCoord (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent) (reply : Reply)
    (stage propagate : Bool) : (s.publishSpend cfg req i reply stage propagate).state.coordHighWater = s.coordHighWater := by
  unfold NodeState.publishSpend; cases propagate <;> rfl

theorem reserveSlotCoord (s : NodeState) (hot escape : Digest) :
    (s.reserveSlot hot escape).coordHighWater = s.coordHighWater := by
  unfold NodeState.reserveSlot; split <;> rfl

theorem evaluatedCoord (s : NodeState) (key : ReplayKey) (peers : Nat) : (s.evaluated key peers).coordHighWater = s.coordHighWater := by
  unfold NodeState.evaluated; split <;> rfl

theorem registerSpendCoord (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) (i : HolderIntent)
    (hot escape : CheckedTx) (charges : List Reservation) :
    (s.registerSpend cfg env req i hot escape charges).state.coordHighWater = s.coordHighWater := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals
    simp only [idPure, publishSpendCoord, reserveSlotCoord, NodeState.acceptanceSchedule,
      NodeState.refreshWindows, NodeState.addReplay, NodeState.retainMembers]
    try rfl

theorem freshSpendCoord (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) (i : HolderIntent) :
    (s.freshSpend cfg env req i).state.coordHighWater = s.coordHighWater := by
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals
    simp only [idPure, publishSpendCoord, reserveSlotCoord, registerSpendCoord, evaluatedCoord,
      NodeState.addReplay]
    try rfl

theorem registrationNow (env : StepEnv) {s t : NodeState} (same : s.coordHighWater = t.coordHighWater) :
    (env.registrationSample s).nowEff = (env.registrationSample t).nowEff := by
  unfold StepEnv.registrationSample
  split <;> simp [StepEnv.effective, same]

theorem ruleSpendCoord (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (pin : PinVerdict) :
    (s.ruleSpend cfg env req i pin).state.coordHighWater = s.coordHighWater := by
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, publishSpendCoord, freshSpendCoord, NodeState.acceptanceSchedule,
    NodeState.refreshWindows]

theorem registrationPins (env : StepEnv) (y : NodeState) (a : Bool) (d : Nat) (sl : List SelectedSlot)
    (it : List HolderIntent) :
    env.registrationSample { y with armed := a, overlayDeadline := d, selectedSlots := sl, intents := it } =
      env.registrationSample y := by
  unfold StepEnv.registrationSample
  split <;> rfl

theorem commitGatePins (cfg : Config) (env : StepEnv) (expiry : Nat) (y : NodeState) (a : Bool) (d : Nat)
    (sl : List SelectedSlot) (it : List HolderIntent) :
    env.commitGate cfg { y with armed := a, overlayDeadline := d, selectedSlots := sl, intents := it } expiry =
      env.commitGate cfg y expiry := rfl

theorem pairPins (y : NodeState) (a : Bool) (d : Nat) (sl : List SelectedSlot) (it : List HolderIntent) :
    ({ y with armed := a, overlayDeadline := d, selectedSlots := sl, intents := it } : NodeState).pair = y.pair := rfl

theorem bindIntentTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (req : SpendRequest)
    {il ir : HolderIntent} (iEq : il.erase = ir.erase) :
    (l.bindIntent cfg req il).erase = (r.bindIntent cfg req ir).erase := by
  rw [NodeState.eraseEq twin.erase, HolderIntent.eraseEq iEq]; rfl

theorem ruleSpendTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (req : SpendRequest) {il ir : HolderIntent} (iEq : il.erase = ir.erase)
    (pl pr : PinVerdict) (invalid : (pl == .invalid) = (pr == .invalid))
    (belowL : Below (l.ruleSpend cfg env req il pl).state
      (env.registrationSample (l.ruleSpend cfg env req il pl).state).nowEff)
    (belowR : Below (r.ruleSpend cfg env req ir pr).state
      (env.registrationSample (r.ruleSpend cfg env req ir pr).state).nowEff) :
    TwinT cfg (l.ruleSpend cfg env req il pl) (r.ruleSpend cfg env req ir pr) := by
  have prev (s : NodeState) (i : HolderIntent) (p : PinVerdict)
      (below : Below (s.ruleSpend cfg env req i p).state
        (env.registrationSample (s.ruleSpend cfg env req i p).state).nowEff) :
      Below s (env.registrationSample s).nowEff := by
    rw [registrationNow env (ruleSpendCoord cfg s env req i p)] at below
    exact Below.back (ruleSpendSteady cfg s env req i p) below
  have pruneL := prev l il pl belowL
  have pruneR := prev r ir pr belowR
  have base := twin.withPins
  generalize hL : l.ruleSpend cfg env req il pl = A at belowL ⊢
  generalize hR : r.ruleSpend cfg env req ir pr = B at belowR ⊢
  rw [registrationNow env (twin.field NodeState.coordHighWater (fun _ => rfl))] at pruneL
  rw [NodeState.eraseEq twin.erase] at hL pruneL
  rw [HolderIntent.eraseEq iEq] at hL
  unfold NodeState.ruleSpend at hL hR
  simp only [Id.run, idPure, NodeState.acceptedReplay, invalid,
    registrationPins, commitGatePins, pairPins] at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | (refine publishSpendTwin ?_ req ?_ _ _ _
       · first
           | exact base
           | exact scheduleTwin base _ _ (Below.ofPin (publishSpendPin _ _ _ _ _ _ _) belowL)
               (Below.ofPin (publishSpendPin _ _ _ _ _ _ _) belowR)
       · rfl)
    | exact freshSpendTwin base _ req rfl pruneL pruneR belowL belowR

theorem spendOwnerWithTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (req : SpendRequest) (pl pr : PinVerdict) (invalid : (pl == .invalid) = (pr == .invalid))
    (belowL : Below (l.spendOwnerWith cfg env req pl).state
      (env.registrationSample (l.spendOwnerWith cfg env req pl).state).nowEff)
    (belowR : Below (r.spendOwnerWith cfg env req pr).state
      (env.registrationSample (r.spendOwnerWith cfg env req pr).state).nowEff) :
    TwinT cfg (l.spendOwnerWith cfg env req pl) (r.spendOwnerWith cfg env req pr) := by
  rcases admitNonceTwin twin env (.spend req) with ⟨reason, el, er⟩ | ⟨al, ar, n, ol, or, admitted⟩
  · simp only [NodeState.spendOwnerWith, el, er]
    exact refuseTwin twin reason false
  · simp only [NodeState.spendOwnerWith, ol, or, Id.run, idPure] at belowL belowR ⊢
    have canRelay := admitted.field (fun s => s.canRelay cfg (.spend req)) (fun _ => rfl)
    simp only [canRelay] at belowL ⊢
    split
    · exact refuseTwin admitted _ _
    · split
      · exact refuseTwin admitted _ _
      · split
        · exact relayTwin admitted _ _
        · exact ruleSpendTwin admitted env req (bindIntentTwin admitted req (il := NodeState.spendIntent cfg env req n pl)
            (ir := NodeState.spendIntent cfg env req n pr) rfl) pl pr invalid
            (by simpa only [*, Bool.false_eq_true, ite_false] using belowL)
            (by simpa only [*, Bool.false_eq_true, ite_false] using belowR)

theorem spendOwnerCfg {cl cr : Config} (twinCfg : ordinaryPinTwin cl cr) (s : NodeState) (env : StepEnv)
    (req : SpendRequest) : s.spendOwner cl env req = s.spendOwnerWith cr env req (cl.crypto.pinVerdict req.pin) := by
  unfold NodeState.spendOwner
  rw [twinCfg.eq]
  rfl

theorem spendOwnerTwin {cl cr : Config} (twinCfg : ordinaryPinTwin cl cr) {l r : NodeState} (twin : Twin cr l r)
    (env : StepEnv) (req : SpendRequest)
    (belowL : Below (l.spendOwner cl env req).state (env.registrationSample (l.spendOwner cl env req).state).nowEff)
    (belowR : Below (r.spendOwner cr env req).state (env.registrationSample (r.spendOwner cr env req).state).nowEff) :
    TwinT cr (l.spendOwner cl env req) (r.spendOwner cr env req) := by
  rw [spendOwnerCfg twinCfg] at belowL ⊢
  exact spendOwnerWithTwin twin env req _ _ (twinCfg.invalid req.pin) belowL belowR

theorem registerRefreshTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (reg : StepEnv)
    (req : RefreshRequest) : TwinT cfg (l.registerRefresh cfg reg req) (r.registerRefresh cfg reg req) := by
  have base := twin.withPins
  have evaluatedBase := fun key => by simpa only [evaluatedPins] using evaluatedTwin base key
  generalize hL : l.registerRefresh cfg reg req = A
  generalize hR : r.registerRefresh cfg reg req = B
  unfold NodeState.registerRefresh at hL hR
  rw [NodeState.eraseEq twin.erase] at hL
  simp only [Id.run, idPure, evaluatedPins, Candidate.find, NodeState.candidateRoom,
    NodeState.refreshReplacementOk] at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | exact refuseTwin base _ _
    | exact refuseTwin (evaluatedBase _) _ _
    | (refine relayTwin ?_ _ _
       refine addReplayTwin (retainMembersTwin ?_ _) _ _ _
       first
         | exact base.update rfl rfl rfl rfl rfl rfl rfl rfl rfl
         | exact (evaluatedBase _).update rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem ingressRefreshCoord (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest)
    (admitted : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env (.refresh req) = .ok (admitted, n)) :
    (s.ingressRefresh cfg env req).state.coordHighWater = admitted.coordHighWater := by
  unfold NodeState.ingressRefresh
  rw [ok]
  simp only [Id.run]
  repeat' split
  all_goals
    simp only [idPure, refuseState, relayState]
    try rfl
  all_goals
    unfold NodeState.registerRefresh
    simp only [Id.run]
    repeat' split
    all_goals
      simp only [idPure, refuseState, relayState, evaluatedCoord, NodeState.addReplay,
        NodeState.retainMembers]
      try rfl

theorem ingressRefreshPrune (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest)
    (admitted : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env (.refresh req) = .ok (admitted, n))
    (below : Below (s.ingressRefresh cfg env req).state
      (env.registrationSample (s.ingressRefresh cfg env req).state).nowEff) :
    Below admitted (env.registrationSample admitted).nowEff := by
  rw [registrationNow env (ingressRefreshCoord cfg s env req admitted n ok)] at below
  exact Below.pin (admitNoncePin cfg s env _ admitted n ok) (Below.back (ingressRefreshSteady cfg s env req) below)

theorem ingressRefreshTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (req : RefreshRequest)
    (belowL : Below (l.ingressRefresh cfg env req).state
      (env.registrationSample (l.ingressRefresh cfg env req).state).nowEff)
    (belowR : Below (r.ingressRefresh cfg env req).state
      (env.registrationSample (r.ingressRefresh cfg env req).state).nowEff) :
    TwinT cfg (l.ingressRefresh cfg env req) (r.ingressRefresh cfg env req) := by
  rcases admitNonceTwin twin env (.refresh req) with ⟨reason, el, er⟩ | ⟨al, ar, n, ol, or, admitted⟩
  · generalize hL : l.ingressRefresh cfg env req = A
    generalize hR : r.ingressRefresh cfg env req = B
    unfold NodeState.ingressRefresh at hL hR
    rw [el] at hL
    rw [er] at hR
    subst hL hR
    exact refuseTwin twin reason false
  · have pruneR := ingressRefreshPrune cfg r env req ar n or belowR
    have pruneL := ingressRefreshPrune cfg l env req al n ol belowL
    generalize hL : l.ingressRefresh cfg env req = A
    generalize hR : r.ingressRefresh cfg env req = B
    unfold NodeState.ingressRefresh at hL hR
    rw [ol] at hL
    rw [or] at hR
    simp only at hL hR
    have base := admitted.withPins
    rw [registrationNow env (admitted.field NodeState.coordHighWater (fun _ => rfl))] at pruneL
    have pruneL : Below { ar with
        armed := al.armed
        overlayDeadline := al.overlayDeadline
        selectedSlots := al.selectedSlots
        intents := al.intents } (env.registrationSample ar).nowEff :=
      NodeState.eraseEq admitted.erase ▸ pruneL
    have pruned := (pruneTwin base _ pruneL pruneR).withPins
    rw [NodeState.eraseEq admitted.erase] at hL
    have canRelay := base.field (fun s => s.canRelay cfg (.refresh req)) (fun _ => rfl)
    rw [canRelay] at hL
    simp only [Id.run, idPure, NodeState.acceptedReplay, NodeState.subordinated,
      NodeState.historyRoom, NodeState.evaluationFootprint, registrationPins] at hL hR
    repeat' split at hL
    all_goals
      subst hL
      simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
      subst hR
    all_goals first
      | exact refuseTwin base _ _
      | exact relayTwin base _ _
      | (rw [NodeState.eraseEq (pruneTwin base _ pruneL pruneR).erase]
         exact registerRefreshTwin pruned _ _)

theorem startLe (xs : List HolderIntent) (t : Nat) :
    xs.foldl (fun t i => if i.localDuress then min t i.firstSeen else t) t ≤ t := by
  induction xs generalizing t with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    split
    · exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
    · exact ih _

theorem startNoDuress (xs : List HolderIntent) (t : Nat) (none : xs.any HolderIntent.localDuress = false) :
    xs.foldl (fun t i => if i.localDuress then min t i.firstSeen else t) t = t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at none
    simp only [List.foldl_cons, none.1, Bool.false_eq_true, ite_false]
    exact ih _ none.2

theorem capMono (cfg : Config) (now : Nat) (cands : List Candidate) (a b : Nat) (le : a ≤ b) :
    cands.foldl (Candidate.capDeadline cfg now) a ≤ cands.foldl (Candidate.capDeadline cfg now) b := by
  induction cands generalizing a b with
  | nil => exact le
  | cons c rest ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [capDeadlineEq]
    split <;> omega

theorem holderDecisionTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (now : Nat)
    {il ir : HolderIntent} (same : il.erase = ir.erase) :
    Twin cfg (l.holderDecision cfg now il) (r.holderDecision cfg now ir) := by
  have cands := twin.candidates
  have ratchetEq := twin.ratchet
  have armedL : (l.holderDecision cfg now il).armed = (l.armed || (l.matchingIntents il).any HolderIntent.localDuress) := by
    rw [holderDecisionEq]; rfl
  have armedR : (r.holderDecision cfg now ir).armed = (r.armed || (r.matchingIntents ir).any HolderIntent.localDuress) := by
    rw [holderDecisionEq]; rfl
  have deadlineL : (l.holderDecision cfg now il).overlayDeadline =
      if l.armed = true then max (min l.overlayDeadline (l.computeDeadline cfg now (l.matchingIntents il))) now
      else l.computeDeadline cfg now (l.matchingIntents il) := by rw [holderDecisionEq]; rfl
  have deadlineR : (r.holderDecision cfg now ir).overlayDeadline =
      if r.armed = true then max (min r.overlayDeadline (r.computeDeadline cfg now (r.matchingIntents ir))) now
      else r.computeDeadline cfg now (r.matchingIntents ir) := by rw [holderDecisionEq]; rfl
  have computed : ∀ (s : NodeState) (m : List HolderIntent), s.computeDeadline cfg now m =
      max (s.candidates.foldl (Candidate.capDeadline cfg (max s.ratchet now))
        (m.foldl (fun t i => if i.localDuress then min t i.firstSeen else t) (max s.ratchet now) +
          cfg.policy.duressDelay)) now := fun s m => computeDeadlineEq cfg s now m
  have order : ∀ (x y : NodeState) (ix iy : HolderIntent), x.candidates = y.candidates → x.ratchet = y.ratchet →
      (y.matchingIntents iy).any HolderIntent.localDuress = false →
      x.computeDeadline cfg now (x.matchingIntents ix) ≤ y.computeDeadline cfg now (y.matchingIntents iy) := by
    intro x y ix iy c rt none
    rw [computed, computed, startNoDuress _ _ none, c, rt]
    have := capMono cfg (max y.ratchet now) y.candidates _ _
      (Nat.add_le_add_right (rt ▸ startLe (x.matchingIntents ix) (max x.ratchet now)) cfg.policy.duressDelay)
    omega
  have geNow : ∀ (x : NodeState) (m : List HolderIntent), now ≤ x.computeDeadline cfg now m := by
    intro x m; rw [computed]; exact Nat.le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NodeState.eraseEq twin.erase, HolderIntent.eraseEq same]
    rfl
  · refine .cons (by cases il; cases ir; simp only [HolderIntent.erase, HolderIntent.retire, HolderIntent.mk.injEq] at same ⊢; simp_all) ?_
    refine forall₂Filter twin.intents _ _ (fun a b eq => ?_)
    simp only [HolderIntent.retire, HolderIntent.eraseKey same, HolderIntent.eraseKey eq]
  · have bound : il.boundPair = ir.boundPair := by have h := congrArg HolderIntent.boundPair same; exact h
    refine forall₂Map (R := fun (a b : SelectedSlot) => a.escapeId = b.escapeId ∧ a.spendId = b.spendId)
      ?_ _ _ (fun a b rel => ⟨rel.1, rel.2, .inr ⟨rfl, rfl⟩⟩)
    refine forall₂Map twin.slots _ _ (fun a b rel => ?_)
    simp only [bound, rel.1]
    split <;> first | exact ⟨rfl, rel.2.1⟩ | exact ⟨rel.1, rel.2.1⟩
  · intro la ra
    rw [armedL, Bool.or_eq_false_iff] at la
    rw [armedR, Bool.or_eq_false_iff] at ra
    rw [deadlineL, deadlineR, ite_eq_right (show ¬l.armed = true by simp [la.1]), ite_eq_right (show ¬r.armed = true by simp [ra.1])]
    exact Nat.le_antisymm (order l r il ir cands ratchetEq ra.2) (order r l ir il cands.symm ratchetEq.symm la.2)
  · intro la ra
    rw [armedR, Bool.or_eq_false_iff] at ra
    rw [deadlineL, deadlineR, ite_eq_right (show ¬r.armed = true by simp [ra.1])]
    have := order l r il ir cands ratchetEq ra.2
    have := geNow l (l.matchingIntents il)
    split <;> omega
  · intro ra la
    rw [armedL, Bool.or_eq_false_iff] at la
    rw [deadlineL, deadlineR, ite_eq_right (show ¬l.armed = true by simp [la.1])]
    have := order r l ir il cands.symm ratchetEq.symm la.2
    have := geNow r (r.matchingIntents ir)
    split <;> omega

theorem countHolderTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (peer : NodeId)
    (key : CarrierKey) :
    (l.countHolder cfg env peer key = none ∧ r.countHolder cfg env peer key = none) ∨
      ∃ tl tr, l.countHolder cfg env peer key = some tl ∧ r.countHolder cfg env peer key = some tr ∧
        Twin cfg tl tr := by
  have found := forall₂Find twin.intents (fun i => i.key == key) (fun i => i.key == key)
    (fun a b same => by rw [HolderIntent.eraseEq same]; rfl)
  unfold NodeState.countHolder
  simp only [bind, Option.bind]
  rcases found with ⟨nl, nr⟩ | ⟨il, ir, fl, fr, same⟩
  · rw [nl, nr]
    exact .inl ⟨rfl, rfl⟩
  · rw [fl, fr, HolderIntent.eraseEq same]
    dsimp only
    repeat' split
    all_goals first
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨_, _, rfl, rfl, holderDecisionTwin twin _ rfl⟩
      | exact .inr ⟨_, _, rfl, rfl, putIntentTwin twin rfl⟩

theorem ingressSpendTwin {cl cr : Config} (twinCfg : ordinaryPinTwin cl cr) {l r : NodeState} (twin : Twin cr l r)
    (env : StepEnv) (token : SpendToken) (req : SpendRequest)
    (belowL : Below (l.ingressSpend cl env token req).state
      (env.registrationSample (l.ingressSpend cl env token req).state).nowEff)
    (belowR : Below (r.ingressSpend cr env token req).state
      (env.registrationSample (r.ingressSpend cr env token req).state).nowEff) :
    TwinT cr (l.ingressSpend cl env token req) (r.ingressSpend cr env token req) := by
  have tokens : l.inFlightTokens = r.inFlightTokens := twin.field NodeState.inFlightTokens (fun _ => rfl)
  unfold NodeState.ingressSpend at belowL belowR ⊢
  rw [tokens, twin.field NodeState.nonceLog (fun _ => rfl)] at belowL ⊢
  split
  · exact refuseTwin twin _ _
  · rename_i held
    simp only [held] at belowL belowR
    have twinOwner := spendOwnerTwin twinCfg twin env req belowL belowR
    exact ⟨releaseTokenTwin twinOwner.1 token, twinOwner.2.1, twinOwner.2.2⟩

theorem countHolderCoord (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId) (key : CarrierKey)
    (t : NodeState) (counted : s.countHolder cfg env peer key = some t) : t.coordHighWater = s.coordHighWater := by
  simp only [NodeState.countHolder, bind, Option.bind] at counted
  split at counted
  · contradiction
  · simp only at counted
    repeat' split at counted
    all_goals first
      | contradiction
      | (simp only [Option.some.injEq] at counted; subst counted; rfl)

theorem lookupCarrierTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (env : StepEnv) (receipt : CarrierReceipt) (outer : Bool) :
    l.lookupCarrier cfg env receipt outer = r.lookupCarrier cfg env receipt outer := by
  have owner : l.carrierNonce receipt env = r.carrierNonce receipt env :=
    twin.field (fun s => s.carrierNonce receipt env) (fun _ => rfl)
  have poisoned := twin.field NodeState.poisoned (fun _ => rfl)
  have locked := twin.field NodeState.lockedDown (fun _ => rfl)
  have water := twin.field NodeState.coordHighWater (fun _ => rfl)
  unfold NodeState.lookupCarrier
  simp only [Id.run, idPure, poisoned, locked, water, owner]
  split
  · rfl
  · cases foundNonce : r.carrierNonce receipt env with
    | none => rfl
    | some n =>
      let belongs := fun (i : HolderIntent) =>
        i.nonceKey == n.key && i.expiryWall == n.expiry && some i.deadlineMono == n.monoDeadline
      have found := forall₂Find twin.intents belongs belongs (fun a b same => by rw [HolderIntent.eraseEq same])
      rcases found with ⟨fl, fr⟩ | ⟨il, ir, fl, fr, same⟩
      · simp only [belongs] at fl fr
        simp only [fl, fr]
      · simp only [belongs] at fl fr
        simp only [fl, fr]
        rw [HolderIntent.eraseEq same]
        rfl

theorem carrierTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (key : CarrierKey) :
    (l.carrier key = none ∧ r.carrier key = none) ∨
    ∃ il ir, l.carrier key = some il ∧ r.carrier key = some ir ∧ il.erase = ir.erase :=
  forall₂Find twin.intents _ _ (fun a b same => by rw [HolderIntent.eraseEq same]; rfl)

theorem confirmCarrierTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (env : StepEnv) (receipt : CarrierReceipt) (key : CarrierKey) :
    TwinT cfg (l.confirmCarrier cfg env receipt key) (r.confirmCarrier cfg env receipt key) := by
  unfold NodeState.confirmCarrier
  dsimp only
  rw [lookupCarrierTwin twin]
  split
  · exact ⟨twin, rfl, rfl⟩
  · rcases countHolderTwin twin env receipt.peer key with ⟨fl, fr⟩ | ⟨_, _, fl, fr, pair⟩
    · rw [fl, fr]
      exact ⟨twin, rfl, rfl⟩
    · rw [fl, fr]
      exact ⟨pair, rfl, rfl⟩

theorem alternateMemoTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) {il ir : HolderIntent}
    (same : il.erase = ir.erase) (peer : NodeId) (value : Option Alternate) :
    Twin cfg (l.putIntent (il.recordAlternate peer value)) (r.putIntent (ir.recordAlternate peer value)) := by
  apply putIntentTwin twin
  rw [HolderIntent.eraseEq same]
  rfl

theorem startAlternateTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (receipt : CarrierReceipt) (key : CarrierKey) (owner : SpendToken)
    (req : SpendRequest) (outer : Bool) :
    TwinT cfg (l.startAlternate cfg receipt key owner req outer) (r.startAlternate cfg receipt key owner req outer) := by
  unfold NodeState.startAlternate
  simp only [Id.run, idPure, twin.field NodeState.alternateWork (fun _ => rfl),
    twin.field NodeState.alternateInvocation (fun _ => rfl)]
  split
  · exact ⟨twin, rfl, rfl⟩
  · rcases carrierTwin twin key with ⟨fl, fr⟩ | ⟨il, ir, fl, fr, same⟩
    · rw [fl, fr]
      exact ⟨twin, rfl, rfl⟩
    · rw [fl, fr]
      have alt : il.alternate receipt.peer = ir.alternate receipt.peer := by
        rw [HolderIntent.eraseEq same]
        rfl
      simp only [alt]
      split
      · exact ⟨twin, rfl, rfl⟩
      · have pair := alternateMemoTwin twin same receipt.peer
          (some (.pending receipt.signatureTag (cfg.crypto.claimTag receipt.signatureTag)))
        let invocation := r.alternateInvocation + 1
        let claim : AlternateClaim :=
          ⟨key, receipt, cfg.crypto.claimTag receipt.signatureTag, owner, outer, invocation⟩
        let work : AlternateWork := ⟨claim, req⟩
        exact ⟨pair.keep (congrArg (fun s : NodeState =>
          { s with alternateWork := some work, alternateInvocation := invocation }) pair.erase),
          rfl, rfl⟩

theorem finishCarrierReceiptTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (env : StepEnv) (receipt : CarrierReceipt) (outer : Bool) (v : CarrierLookup) :
    TwinT cfg (l.finishCarrierReceipt cfg env receipt outer v) (r.finishCarrierReceipt cfg env receipt outer v) := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | exact ⟨twin, rfl, rfl⟩ | skip
  split
  · exact ⟨twin, rfl, rfl⟩
  · have sample : env.registrationSample l = env.registrationSample r :=
      twin.field (fun s => env.registrationSample s) (fun _ => by cases env.registration <;> rfl)
    rw [sample]
    exact confirmCarrierTwin twin _ _ _

theorem resolveCarrierTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (env : StepEnv) (peer : NodeId) (req : SpendRequest) (token : SpendToken) (outer : Bool) :
    TwinT cfg (l.resolveCarrier cfg env peer req token outer) (r.resolveCarrier cfg env peer req token outer) := by
  unfold NodeState.resolveCarrier
  dsimp only
  rw [lookupCarrierTwin twin]
  split
  · exact startAlternateTwin twin _ _ _ _ _
  · exact finishCarrierReceiptTwin twin _ _ _ _

theorem completeAlternateTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (env : StepEnv) (claim : AlternateClaim) (unwind : Bool) :
    TwinT cfg (l.completeAlternate cfg env claim unwind) (r.completeAlternate cfg env claim unwind) := by
  let sl := { l with alternateWork := none }
  let sr := { r with alternateWork := none }
  have released : Twin cfg sl sr := twin.keep (congrArg (fun s : NodeState => { s with alternateWork := none }) twin.erase)
  unfold NodeState.completeAlternate
  simp only [Id.run, idPure, twin.field NodeState.alternateWork (fun _ => rfl)]
  split
  · rename_i work _
    split
    · exact ⟨twin, rfl, rfl⟩
    · rcases carrierTwin released claim.key with ⟨fl, fr⟩ | ⟨il, ir, fl, fr, same⟩
      · simp only [sl, sr] at fl fr
        rw [fl, fr]
        exact ⟨released, rfl, rfl⟩
      · simp only [sl, sr] at fl fr
        rw [fl, fr]
        have alt : il.alternate claim.receipt.peer = ir.alternate claim.receipt.peer := by
          rw [HolderIntent.eraseEq same]
          rfl
        have hash : il.carrierHash = ir.carrierHash := by rw [HolderIntent.eraseEq same]
        have nonce : ({ l with alternateWork := none } : NodeState).carrierNonce claim.receipt env =
            ({ r with alternateWork := none } : NodeState).carrierNonce claim.receipt env :=
          released.field (fun s => s.carrierNonce claim.receipt env) (fun _ => rfl)
        simp only [alt, hash, nonce]
        split
        · exact ⟨released, rfl, rfl⟩
        · split
          · exact ⟨alternateMemoTwin released same _ none, rfl, rfl⟩
          · split
            · exact ⟨released, rfl, rfl⟩
            · let result := some (if cfg.crypto.carrierHash work.request == ir.carrierHash then
                Alternate.resolved claim.receipt.signatureTag else .spent)
              let nl := ({ l with alternateWork := none } : NodeState).putIntent
                (il.recordAlternate claim.receipt.peer result)
              let nr := ({ r with alternateWork := none } : NodeState).putIntent
                (ir.recordAlternate claim.receipt.peer result)
              have pair : Twin cfg nl nr := alternateMemoTwin released same claim.receipt.peer result
              change TwinT cfg
                (nl.finishCarrierReceipt cfg env claim.receipt claim.outerStale
                  (nl.lookupCarrier cfg env claim.receipt claim.outerStale))
                (nr.finishCarrierReceipt cfg env claim.receipt claim.outerStale
                  (nr.lookupCarrier cfg env claim.receipt claim.outerStale))
              rw [lookupCarrierTwin pair]
              exact finishCarrierReceiptTwin pair _ _ _ _
  · exact ⟨twin, rfl, rfl⟩

theorem confirmCarrierCoord (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (key : CarrierKey) :
    (s.confirmCarrier cfg env receipt key).state.coordHighWater = s.coordHighWater := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact countHolderCoord cfg s env receipt.peer key _ ‹_›

theorem resolveCarrierCoord (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (outer : Bool) :
    (s.resolveCarrier cfg env peer req token outer).state.coordHighWater = s.coordHighWater := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · unfold NodeState.startAlternate
    simp only [Id.run, idPure]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  · unfold NodeState.finishCarrierReceipt
    split
    · split
      · rfl
      · exact confirmCarrierCoord cfg s _ _ _
    · rfl

theorem acquireTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (token : SpendToken) :
    TwinT cfg (if l.inFlightTokens.contains token then (⟨l, .ok, []⟩ : Transition Empty) else l.acquire cfg token)
      (if r.inFlightTokens.contains token then ⟨r, .ok, []⟩ else r.acquire cfg token) := by
  have tokens : l.inFlightTokens = r.inFlightTokens := twin.field NodeState.inFlightTokens (fun _ => rfl)
  have signing : l.refusesSigning = r.refusesSigning := twin.field NodeState.refusesSigning (fun _ => rfl)
  unfold NodeState.acquire
  rw [signing, tokens]
  simp only
  repeat' split
  all_goals first
    | exact ⟨twin, rfl, rfl⟩
    | exact refuseTwin twin _ _
    | exact ⟨twin.update (congrArg (fun e : NodeState => ({ e with inFlightTokens := token :: r.inFlightTokens } :
          NodeState)) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

theorem relaySpendTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (fl fr : NodeState → Transition RelayDelivery)
    (ingress : ∀ a b, Twin cfg a b → Below (fl a).state (env.registrationSample (fl a).state).nowEff →
      Below (fr b).state (env.registrationSample (fr b).state).nowEff → TwinT cfg (fl a) (fr b))
    (belowL : Below (l.relaySpend cfg env peer req token fl).state
      (env.registrationSample (l.relaySpend cfg env peer req token fl).state).nowEff)
    (belowR : Below (r.relaySpend cfg env peer req token fr).state
      (env.registrationSample (r.relaySpend cfg env peer req token fr).state).nowEff) :
    TwinT cfg (l.relaySpend cfg env peer req token fl) (r.relaySpend cfg env peer req token fr) := by
  have lift (s : NodeState)
      (below : Below (s.resolveCarrier cfg (env.effective s) peer req token false).state
        (env.registrationSample (s.resolveCarrier cfg (env.effective s) peer req token false).state).nowEff) :
      Below s (env.registrationSample s).nowEff := by
    rw [registrationNow env (resolveCarrierCoord cfg s _ peer req token false)] at below
    exact Below.back (resolveCarrierSteady cfg s _ peer req token false) below
  have acq := acquireTwin twin token
  generalize hl : (if l.inFlightTokens.contains token then (⟨l, .ok, []⟩ : Transition Empty)
    else l.acquire cfg token) = al at acq
  generalize hr : (if r.inFlightTokens.contains token then (⟨r, .ok, []⟩ : Transition Empty)
    else r.acquire cfg token) = ar at acq
  unfold NodeState.relaySpend at belowL belowR ⊢
  simp only [Id.run, idPure, hl, hr, acq.2.1,
    twin.field NodeState.nonceLog (fun _ => rfl)] at belowL belowR ⊢
  split
  · exact refuseTwin twin _ _
  · split
    · split
      · have pair := resolveCarrierTwin (releaseTokenTwin twin token) env peer req token false
        exact ⟨pair.1, pair.2.1, rfl⟩
      · exact ⟨releaseTokenTwin twin token, rfl, rfl⟩
    · split
      · exact ⟨acq.1, acq.2.1, rfl⟩
      · have owned := ingress al.state ar.state acq.1 (lift _ (by simpa only [*, Bool.false_eq_true, ite_false] using belowL))
            (lift _ (by simpa only [*, Bool.false_eq_true, ite_false] using belowR))
        have eff : env.effective (fl al.state).state = env.effective (fr ar.state).state :=
          owned.1.field (fun s => env.effective s) (fun _ => rfl)
        have resolved := resolveCarrierTwin owned.1 (env.effective (fr ar.state).state) peer req token false
        rw [eff]
        exact ⟨resolved.1, resolved.2.1, owned.2.2⟩

theorem receiveRelayTwin {cl cr : Config} (twinCfg : ordinaryPinTwin cl cr) {l r : NodeState} (twin : Twin cr l r)
    (env : StepEnv) (peer : NodeId) (req : Request) (token : SpendToken)
    (belowL : Below (l.receiveRelay cl env peer req token).state
      (env.registrationSample (l.receiveRelay cl env peer req token).state).nowEff)
    (belowR : Below (r.receiveRelay cr env peer req token).state
      (env.registrationSample (r.receiveRelay cr env peer req token).state).nowEff) :
    TwinT cr (l.receiveRelay cl env peer req token) (r.receiveRelay cr env peer req token) := by
  have relayCfg : (fun (s : NodeState) => s.relaySpend cl) = (fun s => s.relaySpend cr) := by rw [twinCfg.eq]; rfl
  have refreshCfg : NodeState.ingressRefresh cl = NodeState.ingressRefresh cr := by rw [twinCfg.eq]; rfl
  cases req with
  | refresh rq =>
    change TwinT cr { l.ingressRefresh cl env rq with reply := .ok } { r.ingressRefresh cr env rq with reply := .ok }
    change Below (l.ingressRefresh cl env rq).state
      (env.registrationSample (l.ingressRefresh cl env rq).state).nowEff at belowL
    change Below (r.ingressRefresh cr env rq).state
      (env.registrationSample (r.ingressRefresh cr env rq).state).nowEff at belowR
    rw [refreshCfg] at belowL ⊢
    have pair := ingressRefreshTwin twin env rq belowL belowR
    exact ⟨pair.1, rfl, pair.2.2⟩
  | spend rq =>
    simp only [NodeState.receiveRelay] at belowL belowR ⊢
    have same : l.relaySpend cl = l.relaySpend cr := congrFun relayCfg l
    rw [same] at belowL ⊢
    exact relaySpendTwin twin env peer rq token _ _
      (fun a b pair below below' => ingressSpendTwin twinCfg pair env token rq below below') belowL belowR

theorem setNonceOwnerTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (key : Nonce) (owner : Option SpendToken) (relayBytes : Nat) :
    Twin cfg (l.setNonceOwner key owner relayBytes) (r.setNonceOwner key owner relayBytes) :=
  twin.keep (congrArg (fun s : NodeState => s.setNonceOwner key owner relayBytes) twin.erase)

theorem beginRulingTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (token : SpendToken) (req : SpendRequest) :
    TwinT cfg (l.beginRuling cfg env token req) (r.beginRuling cfg env token req) := by
  unfold NodeState.beginRuling
  simp only [Id.run, twin.field NodeState.inFlightTokens (fun _ => rfl),
    twin.field NodeState.nonceLog (fun _ => rfl)]
  split
  · exact refuseTwin twin _ _
  · rcases admitNonceTwin twin env (.spend req) with ⟨reason, fl, fr⟩ | ⟨al, ar, n, fl, fr, pair⟩
    · rw [fl, fr]
      exact refuseTwin (releaseTokenTwin twin token) _ _
    · rw [fl, fr]
      have canRelay := pair.field (fun s => s.canRelay cfg (.spend req)) (fun _ => rfl)
      simp only [canRelay]
      split
      · exact refuseTwin (releaseTokenTwin pair token) _ _
      · split
        · exact refuseTwin (releaseTokenTwin pair token) _ _
        · split
          · exact relayTwin (releaseTokenTwin pair token) _ _
          · exact ⟨putIntentTwin (setNonceOwnerTwin pair n.key (some token) _) rfl, rfl, rfl⟩

theorem endRulingWithTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (token : SpendToken) (req : SpendRequest) (unwind : Bool) (pl pr : PinVerdict)
    (invalid : (pl == .invalid) = (pr == .invalid))
    (belowL : Below (l.endRulingWith cfg env token req unwind pl).state
      (env.registrationSample (l.endRulingWith cfg env token req unwind pl).state).nowEff)
    (belowR : Below (r.endRulingWith cfg env token req unwind pr).state
      (env.registrationSample (r.endRulingWith cfg env token req unwind pr).state).nowEff) :
    TwinT cfg (l.endRulingWith cfg env token req unwind pl) (r.endRulingWith cfg env token req unwind pr) := by
  unfold NodeState.endRulingWith at belowL belowR ⊢
  simp only [Id.run, idPure, twin.field NodeState.nonceLog (fun _ => rfl)] at belowL belowR ⊢
  split
  · rename_i n hn
    let owns := fun (i : HolderIntent) =>
      i.nonceKey == n.key && i.expiryWall == n.expiry && some i.deadlineMono == n.monoDeadline &&
      i.ruling && !i.retired && i.signatureTag == cfg.crypto.signatureTag req.auth.coordSig &&
      i.carrierHash == cfg.crypto.carrierHash req
    have found := forall₂Find twin.intents owns owns (fun a b same => by rw [HolderIntent.eraseEq same])
    rcases found with ⟨fl, fr⟩ | ⟨il, ir, fl, fr, same⟩
    · simp only [owns] at fl fr
      rw [fl, fr]
      exact refuseTwin twin _ _
    · simp only [owns] at fl fr
      rw [fl, fr]
      simp only [hn, fl] at belowL
      simp only [hn, fr] at belowR
      let released := releaseTokenTwin (setNonceOwnerTwin twin n.key none 0) token
      have deadline : il.deadlineMono = ir.deadlineMono := by rw [HolderIntent.eraseEq same]
      simp only [twin.field NodeState.inFlightTokens (fun _ => rfl),
        twin.field NodeState.refusesSigning (fun _ => rfl), twin.field NodeState.poisoned (fun _ => rfl),
        twin.field (fun s => env.commitGate cfg s req.auth.expiry) (fun _ => rfl),
        twin.field (fun s => env.registrationSample s) (fun _ => by cases env.registration <;> rfl),
        invalid, deadline] at belowL belowR ⊢
      have retired : Twin cfg _ _ := putIntentTwin released
        (i := il.retire) (j := ir.retire) (by rw [HolderIntent.eraseEq same]; rfl)
      split
      · exact refuseTwin twin _ _
      · rename_i hasToken
        split
        · exact ⟨retired, rfl, rfl⟩
        · rename_i active
          split
          · exact refuseTwin retired _ _
          · rename_i signing
            split
            · exact refuseTwin retired _ _
            · rename_i timely
              split
              · exact refuseTwin retired _ _
              · rename_i fit
                rw [ite_eq_right hasToken, ite_eq_right active, ite_eq_right signing, ite_eq_right timely, ite_eq_right fit] at belowL belowR
                exact ruleSpendTwin released env req (by rw [HolderIntent.eraseEq same]; rfl)
                  pl pr invalid belowL belowR
  · exact refuseTwin twin _ _

theorem endRulingTwin {cl cr : Config} (cfgs : ordinaryPinTwin cl cr) {l r : NodeState}
    (twin : Twin cr l r) (env : StepEnv) (token : SpendToken) (req : SpendRequest) (unwind : Bool)
    (belowL : Below (l.endRuling cl env token req unwind).state
      (env.registrationSample (l.endRuling cl env token req unwind).state).nowEff)
    (belowR : Below (r.endRuling cr env token req unwind).state
      (env.registrationSample (r.endRuling cr env token req unwind).state).nowEff) :
    TwinT cr (l.endRuling cl env token req unwind) (r.endRuling cr env token req unwind) := by
  have same : l.endRuling cl env token req unwind =
      l.endRulingWith cr env token req unwind (cl.crypto.pinVerdict req.pin) := by rw [cfgs.eq]; rfl
  rw [same] at belowL ⊢
  exact endRulingWithTwin twin env token req unwind _ _ (cfgs.invalid req.pin) belowL belowR

theorem staleRelayTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (header : ChannelHeader) (req : Request) (token : SpendToken) :
    TwinT cfg (l.staleRelay cfg env header req token) (r.staleRelay cfg env header req token) := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · exact resolveCarrierTwin twin env _ _ token true
    · exact refuseTwin twin _ _
  · exact refuseTwin twin _ _

end S25
