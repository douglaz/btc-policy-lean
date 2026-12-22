prelude
import S25Proofs.Steps

namespace S25

def CheckedTx.HotBound (p : Policy) (c : CheckedTx) : Prop :=
  c.txClass = .hot → c.outflow = outputValue (p.destinations c.tx) ∧
    c.outflow + c.fee ≤ p.hotMaxTx

theorem checkedHotBound (cfg : Config) (expiry : Nat) (role : Role) (m : RawMember)
    (coins : List Coin) (unconfirmed : List Outpoint) (c : CheckedTx)
    (ok : checkedMember cfg expiry role m coins unconfirmed = .ok c) :
    c.HotBound cfg.policy := by
  intro hot
  have eq := (checkedMemberClass _ _ _ _ _ _ _ ok).2
  rw [hot] at eq
  subst role
  refine ⟨?_, checkedHotCharge _ _ _ _ _ _ ok⟩
  unfold checkedMember at ok
  simp only [bind, Except.bind, pure, Except.pure, ifErrorOk] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, made⟩ := ok
  cases made
  rfl

/-- Facts every candidate keeps from its checked registration. -/
def Candidate.Sound (policy : Policy) (sm : UnsignedTx → InputFact → Nat → Digest) (c : Candidate) : Prop :=
  policy.classify c.checked.tx = some c.role ∧
    ∀ share ∈ c.withheldShare, ∃ origin ∈ c.checked.inputFacts.zipIdx, origin.2 = share.inputIdx ∧
      sm c.checked.tx origin.1 origin.2 = share.signingMessage

def Candidate.Same (c d : Candidate) : Prop :=
  c.gen = d.gen ∧ c.checked = d.checked

/-- The bounded form also records the transaction cap at registration. -/
def Candidate.registrationSound (cfg : Config) (c : Candidate) (bounded : Bool) : Prop :=
  if bounded then c.Sound cfg.policy cfg.crypto.signingMessage ∧ c.checked.HotBound cfg.policy
  else c.Sound cfg.policy cfg.crypto.signingMessage

private theorem registrationSound_of (cfg : Config) (c : Candidate) (bounded : Bool)
    (sound : c.Sound cfg.policy cfg.crypto.signingMessage)
    (bound : bounded = true → c.checked.HotBound cfg.policy) :
    c.registrationSound cfg bounded := by
  cases bounded
  · exact sound
  · exact ⟨sound, bound rfl⟩

/-- Every candidate after a transition keeps an earlier checked member and its shares or
is soundly registered, and an opened Hot candidate was already open or `opens` allows it. -/
def CandStep (cfg : Config) (s t : NodeState) (opens : Candidate → Prop) (bounded : Bool := false) : Prop :=
  ∀ c' ∈ t.candidates,
    ((∃ c ∈ s.candidates, c.Same c' ∧ c.withheldShare = c'.withheldShare) ∨
      c'.registrationSound cfg bounded) ∧
      (c'.role = .hot → c'.opened = true → (∃ c ∈ s.candidates, c.Same c' ∧ c.opened = true) ∨ opens c')

def NoOpen (_ : Candidate) : Prop := False

def OpensBy (t : NodeState) (c : Candidate) : Prop :=
  t.armed = true ∨ t.intents.any (HolderIntent.opensNormally c) = true

theorem CandStep.refl {bounded : Bool} (cfg : Config) (s : NodeState) (opens : Candidate → Prop) : CandStep (bounded := bounded) cfg s s opens :=
  fun c mem => ⟨.inl ⟨c, mem, ⟨rfl, rfl⟩, rfl⟩, fun _ h => .inl ⟨c, mem, ⟨rfl, rfl⟩, h⟩⟩

theorem CandStep.subset {bounded : Bool} {cfg : Config} {s t u : NodeState} {opens : Candidate → Prop}
    (step : CandStep (bounded := bounded) cfg s t opens) (sub : ∀ c ∈ u.candidates, c ∈ t.candidates) :
    CandStep (bounded := bounded) cfg s u opens :=
  fun c mem => step c (sub c mem)

theorem CandStep.same {bounded : Bool} {cfg : Config} {s t u : NodeState} {opens : Candidate → Prop}
    (step : CandStep (bounded := bounded) cfg s t opens) (eq : u.candidates = t.candidates) : CandStep (bounded := bounded) cfg s u opens :=
  step.subset (fun _ mem => eq ▸ mem)

theorem CandStep.weaken {bounded : Bool} {cfg : Config} {s t : NodeState} {opens more : Candidate → Prop}
    (step : CandStep (bounded := bounded) cfg s t opens) (imp : ∀ c, opens c → more c) : CandStep (bounded := bounded) cfg s t more :=
  fun c mem => ⟨(step c mem).1, fun hot h => ((step c mem).2 hot h).imp id (imp c)⟩

theorem Candidate.soundOfSame {policy : Policy} {sm : UnsignedTx → InputFact → Nat → Digest} {c d : Candidate}
    (same : c.Same d) (shares : c.withheldShare = d.withheldShare) (sound : c.Sound policy sm) :
    d.Sound policy sm := by
  obtain ⟨_, checked⟩ := same
  simp only [Candidate.Sound, Candidate.role] at sound ⊢
  rw [← checked, ← shares]
  exact sound

theorem CandStep.trans {bounded : Bool} {cfg : Config} {s t u : NodeState} {opens : Candidate → Prop}
    (first : CandStep (bounded := bounded) cfg s t NoOpen) (second : CandStep (bounded := bounded) cfg t u opens) : CandStep (bounded := bounded) cfg s u opens := by
  intro c mem
  obtain ⟨kept, opened⟩ := second c mem
  refine ⟨?_, ?_⟩
  · rcases kept with ⟨mid, midMem, same, shares⟩ | sound
    · rcases (first mid midMem).1 with ⟨old, oldMem, same', shares'⟩ | sound
      · exact .inl ⟨old, oldMem, ⟨same'.1.trans same.1, same'.2.trans same.2⟩, shares'.trans shares⟩
      · have reg : c.registrationSound cfg bounded := by
          cases bounded
          · exact Candidate.soundOfSame same shares sound
          · exact ⟨Candidate.soundOfSame same shares sound.1, same.2 ▸ sound.2⟩
        exact .inr reg
    · exact .inr sound
  · intro hot h
    rcases opened hot h with ⟨mid, midMem, same, midOpen⟩ | allowed
    · have midHot : mid.role = .hot := by simpa [Candidate.role, same.2] using hot
      rcases (first mid midMem).2 midHot midOpen with ⟨old, oldMem, same', oldOpen⟩ | never
      · exact .inl ⟨old, oldMem, ⟨same'.1.trans same.1, same'.2.trans same.2⟩, oldOpen⟩
      · exact False.elim never
    · exact .inr allowed

theorem mapMSome (f : α → Option β) (items : List α) (out : List β) (ok : items.mapM f = some out) :
    ∀ y ∈ out, ∃ x ∈ items, f x = some y := by
  induction items generalizing out with
  | nil =>
    simp at ok
    subst ok
    simp
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at ok
    cases fx : f x with
    | none => simp [fx] at ok
    | some y =>
      cases frest : rest.mapM f with
      | none => simp [fx, frest] at ok
      | some ys =>
        simp [fx, frest, pure] at ok
        subst ok
        intro z mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨x, List.mem_cons_self .., fx⟩
        · obtain ⟨w, wMem, fw⟩ := ih ys frest z tail
          exact ⟨w, List.mem_cons_of_mem _ wMem, fw⟩

theorem signedShares (cfg : Config) (c : CheckedTx) (shares : List Share)
    (ok : NodeState.signed cfg c = some shares) :
    ∀ share ∈ shares, ∃ origin ∈ c.inputFacts.zipIdx, origin.2 = share.inputIdx ∧
      cfg.crypto.signingMessage c.tx origin.1 origin.2 = share.signingMessage := by
  intro share mem
  obtain ⟨⟨fact, idx⟩, origin, made⟩ := mapMSome _ _ _ ok share mem
  refine ⟨(fact, idx), origin, ?_⟩
  simp only [bind, Option.bind] at made
  split at made
  · contradiction
  · simp only at made
    split at made
    · cases made
      exact ⟨rfl, rfl⟩
    · contradiction

theorem CandStep.cons {bounded : Bool} {cfg : Config} {s t u : NodeState} {opens : Candidate → Prop} (c : Candidate)
    (step : CandStep (bounded := bounded) cfg s t opens) (sound : c.registrationSound cfg bounded)
    (closed : c.role = .hot → c.opened = false)
    (eq : u.candidates = c :: t.candidates) : CandStep (bounded := bounded) cfg s u opens := by
  intro d mem
  rw [eq] at mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact ⟨.inr sound, fun hot h => by rw [closed hot] at h; contradiction⟩
  · exact step d tail

theorem CandStep.prepend {bounded : Bool} {cfg : Config} {s t u : NodeState} {opens : Candidate → Prop}
    (step : CandStep (bounded := bounded) cfg s t opens) (new : List Candidate)
    (fresh : ∀ c ∈ new, c.registrationSound cfg bounded ∧ (c.role = .hot → c.opened = false))
    (eq : u.candidates = new ++ t.candidates) : CandStep (bounded := bounded) cfg s u opens := by
  intro d mem
  rw [eq] at mem
  rcases List.mem_append.mp mem with added | old
  · exact ⟨.inr (fresh d added).1, fun hot h => by rw [(fresh d added).2 hot] at h; contradiction⟩
  · exact step d old

theorem CandStep.append {bounded : Bool} {cfg : Config} {s t u : NodeState} {opens : Candidate → Prop}
    (step : CandStep (bounded := bounded) cfg s t opens) {new : List Candidate} (eq : u.candidates = new ++ t.candidates)
    (fresh : ∀ c ∈ new, c.registrationSound cfg bounded ∧ (c.role = .hot → c.opened = false)) :
    CandStep (bounded := bounded) cfg s u opens :=
  step.prepend new fresh eq

@[simp] theorem publishSpendCandidates (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stage propagate : Bool) :
    (s.publishSpend cfg req i reply stage propagate).state.candidates = s.candidates := by
  unfold NodeState.publishSpend
  dsimp only
  split <;> rfl

@[simp] theorem reserveSlotCandidates (s : NodeState) (hot escape : Digest) :
    (s.reserveSlot hot escape).candidates = s.candidates := by
  unfold NodeState.reserveSlot
  split <;> rfl

@[simp] theorem evaluatedCandidates (s : NodeState) (key : ReplayKey) :
    (s.evaluated key).candidates = s.candidates := by
  unfold NodeState.evaluated
  split <;> rfl

@[simp] theorem addReplayCandidates (s : NodeState) (key : ReplayKey) (pair : Option (Digest × Digest))
    (reply : Reply) : (s.addReplay key pair reply).candidates = s.candidates := rfl

@[simp] theorem acceptanceScheduleCandidates (cfg : Config) (s : NodeState) (now : Nat)
    (hot : Option Candidate) : (s.acceptanceSchedule cfg now hot).candidates = s.candidates := rfl

@[simp] theorem retainMembersCandidates (s : NodeState) (members : List CheckedTx) :
    (s.retainMembers members).candidates = s.candidates := rfl

private theorem registerSpendCandWith {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation)
    (hotBound : bounded = true → hot.HotBound cfg.policy)
    (escapeBound : bounded = true → escape.HotBound cfg.policy)
    (hotClass : cfg.policy.classify hot.tx = some hot.txClass)
    (escapeClass : cfg.policy.classify escape.tx = some escape.txClass) :
    CandStep (bounded := bounded) cfg s (s.registerSpend cfg env req i hot escape charges).state NoOpen := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | (refine (CandStep.refl cfg s NoOpen).same ?_
       simp only [idPure, idBind, publishSpendCandidates, reserveSlotCandidates, addReplayCandidates,
         acceptanceScheduleCandidates]
       done)
    | skip
  all_goals
    have hotSigned := signedShares cfg hot _ ‹NodeState.signed cfg hot = some _›
    have escapeSigned := signedShares cfg escape _ ‹NodeState.signed cfg escape = some _›
    refine CandStep.prepend (CandStep.refl cfg s NoOpen) [?hc, ?ec] ?fresh ?eq
    case eq =>
      simp only [idPure, idBind, publishSpendCandidates, reserveSlotCandidates, addReplayCandidates,
        acceptanceScheduleCandidates, retainMembersCandidates]
      rfl
    intro c mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨registrationSound_of _ _ _ ⟨hotClass, hotSigned⟩ hotBound, fun _ => rfl⟩
    · exact ⟨registrationSound_of _ _ _ ⟨escapeClass, escapeSigned⟩ escapeBound, fun _ => rfl⟩

theorem registerSpendCand (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation)
    (hotClass : cfg.policy.classify hot.tx = some hot.txClass)
    (escapeClass : cfg.policy.classify escape.tx = some escape.txClass) :
    CandStep cfg s (s.registerSpend cfg env req i hot escape charges).state NoOpen :=
  registerSpendCandWith cfg s env req i hot escape charges (fun h => by contradiction) (fun h => by contradiction) hotClass escapeClass

theorem CandStep.rebase {bounded : Bool} {cfg : Config} {s s' t : NodeState} {opens : Candidate → Prop}
    (eq : s'.candidates = s.candidates) (step : CandStep (bounded := bounded) cfg s' t opens) : CandStep (bounded := bounded) cfg s t opens := by
  rw [CandStep, eq] at step
  exact step

theorem admitNonceCandidates (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request)
    (admitted : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env r = .ok (admitted, n)) :
    admitted.candidates = s.candidates := by
  unfold NodeState.admitNonce at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

macro "cand_same" : tactic => `(tactic| (
  refine CandStep.same (CandStep.refl _ _ _) ?_
  simp only [idPure, idBind, publishSpendCandidates, reserveSlotCandidates, addReplayCandidates,
    acceptanceScheduleCandidates, refuseState, retainMembersCandidates, evaluatedCandidates, relayState]
  done))

macro "cand_sub" : tactic => `(tactic| (
  simp only [idPure, idBind]
  refine CandStep.subset (CandStep.refl _ _ _) ?_
  intro c mem
  simp only [publishSpendCandidates, reserveSlotCandidates, addReplayCandidates, refuseState,
    evaluatedCandidates] at mem
  first | exact mem | exact pruneCandidates _ _ _ _ mem
  done))

theorem freshSpendCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) : CandStep (bounded := bounded) cfg s (s.freshSpend cfg env req i).state NoOpen := by
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | cand_same
    | cand_sub
    | skip
  all_goals
    simp only [idPure, idBind]
    rename_i hotOk _ _ _ _ _ escapeOk
    refine CandStep.trans ?_ (registerSpendCandWith _ _ _ _ _ _ _ _
      (fun _ => checkedHotBound _ _ _ _ _ _ _ hotOk) (fun _ => checkedHotBound _ _ _ _ _ _ _ escapeOk)
      (checkedMemberClass _ _ _ _ _ _ _ hotOk).1 (checkedMemberClass _ _ _ _ _ _ _ escapeOk).1)
    first
      | exact (CandStep.refl _ _ _).subset (fun c mem => pruneCandidates _ _ _ _ mem)
      | exact (CandStep.refl _ _ _).subset (fun c mem => pruneCandidates _ _ _ _ (by simpa using mem))

theorem ruleSpendCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (pin : PinVerdict) : CandStep (bounded := bounded) cfg s (s.ruleSpend cfg env req i pin).state NoOpen := by
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | cand_same
    | (simp only [idPure, idBind]; exact freshSpendCand _ _ _ _ _)

theorem spendOwnerCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) :
    CandStep (bounded := bounded) cfg s (s.spendOwner cfg env req).state NoOpen := by
  unfold NodeState.spendOwner NodeState.spendOwnerWith
  split
  · exact CandStep.refl cfg s NoOpen
  · rename_i admitted nonce ok
    apply CandStep.rebase (admitNonceCandidates cfg s env _ admitted nonce ok)
    simp only [Id.run]
    repeat' split
    all_goals first
      | cand_same
      | (simp only [idPure, idBind]; exact ruleSpendCand _ _ _ _ _ _)
      | skip
    all_goals done

theorem registerRefreshCand {bounded : Bool} (cfg : Config) (s : NodeState) (reg : StepEnv) (req : RefreshRequest) :
    CandStep (bounded := bounded) cfg s (s.registerRefresh cfg reg req).state NoOpen := by
  unfold NodeState.registerRefresh
  simp only [Id.run]
  repeat' split
  all_goals first
    | cand_same
    | skip
  all_goals
    rename_i ok _ _ _ _ _ _ _ _ _
    obtain ⟨classified, role⟩ := checkedMemberClass _ _ _ _ _ _ _ ok
    refine CandStep.append (CandStep.refl cfg s NoOpen) (new := [?_]) ?_ ?_
    rotate_left
    · simp only [idPure, idBind, relayState, addReplayCandidates, retainMembersCandidates,
        evaluatedCandidates]
      rfl
    intro c mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    subst mem
    refine ⟨registrationSound_of _ _ _ ⟨classified, signedShares cfg _ _ (by assumption)⟩
      (fun _ => checkedHotBound _ _ _ _ _ _ _ ok), fun hot => ?_⟩
    simp [Candidate.role, role] at hot

theorem ingressRefreshCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest) :
    CandStep (bounded := bounded) cfg s (s.ingressRefresh cfg env req).state NoOpen := by
  unfold NodeState.ingressRefresh
  split
  · exact CandStep.refl cfg s NoOpen
  · rename_i admitted nonce ok
    apply CandStep.rebase (admitNonceCandidates cfg s env _ admitted nonce ok)
    simp only [Id.run]
    repeat' split
    all_goals first
      | cand_same
      | (simp only [idPure, idBind]
         exact ((CandStep.refl _ _ _).subset (fun c mem => pruneCandidates _ _ _ _ mem)).trans
           (registerRefreshCand _ _ _ _))
      | skip
    all_goals done

theorem holderDecisionCand {bounded : Bool} (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent) :
    CandStep (bounded := bounded) cfg s (s.holderDecision cfg now i) (OpensBy (s.holderDecision cfg now i)) := by
  intro c' mem
  obtain ⟨c, cMem, made⟩ := holderDecisionCandidates cfg s now i c' mem
  rcases made with rfl | ⟨rfl, accepted, bound⟩
  · exact ⟨.inl ⟨c', cMem, ⟨rfl, rfl⟩, rfl⟩, fun _ h => .inl ⟨c', cMem, ⟨rfl, rfl⟩, h⟩⟩
  · refine ⟨.inl ⟨c, cMem, ⟨rfl, rfl⟩, rfl⟩, fun _ _ => .inr ?_⟩
    cases duress : i.localDuress
    · refine .inr ?_
      simp only [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows,
        List.any_cons, Bool.or_eq_true]
      refine .inl ?_
      simp [HolderIntent.opensNormally, HolderIntent.retire, accepted, duress, Candidate.id]
      simpa [Candidate.id] using bound
    · refine .inl ?_
      simp only [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows, Bool.or_eq_true]
      refine .inr (List.any_eq_true.mpr ⟨i, matchingHead s i, duress⟩)

theorem CandStep.free {bounded : Bool} {cfg : Config} {s t : NodeState} (step : CandStep (bounded := bounded) cfg s t NoOpen)
    (opens : Candidate → Prop) : CandStep (bounded := bounded) cfg s t opens :=
  step.weaken (fun _ never => False.elim never)

theorem countHolderCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (key : CarrierKey) (t : NodeState) (counted : s.countHolder cfg env peer key = some t) :
    CandStep (bounded := bounded) cfg s t (OpensBy t) := by
  simp only [NodeState.countHolder, bind, Option.bind] at counted
  split at counted
  · contradiction
  · simp only at counted
    repeat' split at counted
    all_goals first
      | contradiction
      | (simp only [Option.some.injEq] at counted
         subst counted
         first
           | exact holderDecisionCand cfg s _ _
           | exact (CandStep.refl cfg s _).same rfl)

theorem ingressSpendCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : CandStep (bounded := bounded) cfg s (s.ingressSpend cfg env token req).state NoOpen := by
  unfold NodeState.ingressSpend
  split
  · exact CandStep.refl cfg s NoOpen
  · exact (spendOwnerCand cfg s env req).same rfl

theorem acquireCandidates (cfg : Config) (s : NodeState) (token : SpendToken) :
    (s.acquire cfg token).state.candidates = s.candidates := by
  unfold NodeState.acquire
  simp only
  repeat' split
  all_goals rfl

theorem confirmCarrierCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (key : CarrierKey) :
    CandStep (bounded := bounded) cfg s (s.confirmCarrier cfg env receipt key).state
      (OpensBy (s.confirmCarrier cfg env receipt key).state) := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · exact CandStep.refl cfg s _
  · split
    · exact CandStep.refl cfg s _
    · exact countHolderCand cfg s env receipt.peer key _ ‹_›

theorem finishCarrierReceiptCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (stale : Bool) (v : CarrierLookup) :
    CandStep (bounded := bounded) cfg s (s.finishCarrierReceipt cfg env receipt stale v).state
      (OpensBy (s.finishCarrierReceipt cfg env receipt stale v).state) := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | exact CandStep.refl cfg s _ | skip
  split
  · exact CandStep.refl cfg s _
  · exact confirmCarrierCand cfg s _ _ _

theorem resolveCarrierCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (stale : Bool) :
    CandStep (bounded := bounded) cfg s (s.resolveCarrier cfg env peer req token stale).state
      (OpensBy (s.resolveCarrier cfg env peer req token stale).state) := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · exact (CandStep.refl cfg s _).same (startAlternateCandidates cfg s _ _ _ _ _)
  · exact finishCarrierReceiptCand cfg s _ _ _ _

theorem completeAlternateCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) :
    CandStep (bounded := bounded) cfg s (s.completeAlternate cfg env claim unwind).state
      (OpensBy (s.completeAlternate cfg env claim unwind).state) := by
  unfold NodeState.completeAlternate
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals first
    | exact (CandStep.refl cfg s _).same rfl
    | exact CandStep.rebase (s := s) rfl (finishCarrierReceiptCand cfg _ _ _ _ _)

theorem receiveRelayCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : Request) (token : SpendToken) :
    CandStep (bounded := bounded) cfg s (s.receiveRelay cfg env peer req token).state
      (OpensBy (s.receiveRelay cfg env peer req token).state) := by
  cases req with
  | refresh r => exact (ingressRefreshCand cfg s env r).free _
  | spend r =>
    unfold NodeState.receiveRelay NodeState.relaySpend
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, Transition.withoutEffects]
    all_goals first
      | exact (CandStep.refl cfg s _).same rfl
      | exact CandStep.rebase (s := s) rfl (resolveCarrierCand cfg _ env peer r token false)
      | exact (CandStep.refl cfg s _).same (acquireCandidates cfg s token)
      | exact (ingressSpendCand cfg s env token r).trans (resolveCarrierCand cfg _ _ peer r token false)
      | exact (CandStep.rebase (acquireCandidates cfg s token) (ingressSpendCand cfg _ env token r)).trans
          (resolveCarrierCand cfg _ _ peer r token false)

theorem staleRelayCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (header : ChannelHeader)
    (req : Request) (token : SpendToken) :
    CandStep (bounded := bounded) cfg s (s.staleRelay cfg env header req token).state
      (OpensBy (s.staleRelay cfg env header req token).state) := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · exact (CandStep.refl cfg s _).same (outerReceiptCandidates cfg s env _ _ _)
    · exact CandStep.refl cfg s _
  · exact CandStep.refl cfg s _

theorem beginRulingCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : CandStep (bounded := bounded) cfg s (s.beginRuling cfg env token req).state NoOpen := by
  unfold NodeState.beginRuling
  simp only [Id.run]
  split
  · exact CandStep.refl cfg s _
  · split
    · exact (CandStep.refl cfg s _).same rfl
    · rename_i admitted n ok
      refine CandStep.rebase (admitNonceCandidates cfg s env _ admitted n ok) ?_
      simp only [idPure, idBind]
      split
      · exact (CandStep.refl cfg admitted _).same rfl
      · split
        · exact (CandStep.refl cfg admitted _).same rfl
        · split <;> exact (CandStep.refl cfg admitted _).same rfl

theorem endRulingCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) (unwind : Bool) :
    CandStep (bounded := bounded) cfg s (s.endRuling cfg env token req unwind).state NoOpen := by
  unfold NodeState.endRuling NodeState.endRulingWith
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals first
    | exact (CandStep.refl cfg s _).same rfl
    | exact CandStep.rebase (s := s) rfl (ruleSpendCand cfg _ _ _ _ _)

theorem CandStep.ofTracks {bounded : Bool} {cfg : Config} {s t : NodeState} (opens : Candidate → Prop)
    (tracks : ∀ c' ∈ t.candidates, ∃ c ∈ s.candidates, c.Same c' ∧
      c.withheldShare = c'.withheldShare ∧ c.opened = c'.opened) : CandStep (bounded := bounded) cfg s t opens := by
  intro c' mem
  obtain ⟨c, cMem, same, shares, opened⟩ := tracks c' mem
  exact ⟨.inl ⟨c, cMem, same, shares⟩, fun _ h => .inl ⟨c, cMem, same, opened.trans h⟩⟩

theorem updateCandidateCand {bounded : Bool} (cfg : Config) (s : NodeState) (id : Digest) (f : Candidate → Candidate)
    (keeps : ∀ c, (f c).gen = c.gen ∧ (f c).checked = c.checked ∧
      (f c).withheldShare = c.withheldShare ∧ (f c).opened = c.opened) (opens : Candidate → Prop) :
    CandStep (bounded := bounded) cfg s (s.updateCandidate id f) opens := by
  apply CandStep.ofTracks
  intro c' mem
  obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp mem
  refine ⟨c, cMem, ?_⟩
  split
  · obtain ⟨gen, checked, shares, opened⟩ := keeps c
    exact ⟨⟨gen.symm, checked.symm⟩, shares.symm, opened.symm⟩
  · exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem authorizeCandidates (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest)
    (mode : PartialMode) : (s.authorize cfg env member mode).state.candidates = s.candidates := by
  unfold NodeState.authorize NodeState.commitPartialAuthority
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem dispatchCandidates (s : NodeState) (env : StepEnv) (id : Nat) :
    (s.dispatch env id).state.candidates = s.candidates := by
  unfold NodeState.dispatch
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem dispatchRelayCandidates (s : NodeState) (env : StepEnv) (nonce : Nonce) :
    (s.dispatchRelay env nonce).state.candidates = s.candidates := by
  unfold NodeState.dispatchRelay
  simp only
  repeat' split
  all_goals rfl

theorem proposeCandidates (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) :
    (s.propose cfg env member).state.candidates = s.candidates := by
  unfold NodeState.propose
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem appendAlertCandidates (cfg : Config) (s : NodeState) (event : Alert) :
    (s.appendAlert cfg event).candidates = s.candidates := by
  unfold NodeState.appendAlert NodeState.appendAlertWith
  split <;> rfl

theorem recordWatchCandidates (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx)
    (point : Outpoint) (script : Bytes) : (s.recordWatch cfg env v point script).state.candidates = s.candidates := by
  unfold NodeState.recordWatch
  simp only
  repeat' split
  all_goals first | rfl | exact appendAlertCandidates cfg s _

theorem checkChannelCandidates (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (next : NodeState) (ok : s.checkChannel cfg env h = .ok next) : next.candidates = s.candidates := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

theorem handoffCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (id : Nat) (opens : Candidate → Prop) :
    CandStep (bounded := bounded) cfg s (s.handoff cfg env id).state opens := by
  unfold NodeState.handoff
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind, refuseState]
  all_goals first
    | exact CandStep.refl cfg s opens
    | exact (CandStep.refl cfg s opens).same rfl
    | (refine CandStep.rebase ?_ (updateCandidateCand cfg _ _ _ ?_ opens)
       · rfl
       · exact fun _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem storePartialCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (msg : PartialMessage) (opens : Candidate → Prop) :
    CandStep (bounded := bounded) cfg s (s.storePartial cfg env peer msg).state opens := by
  unfold NodeState.storePartial
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind, refuseState]
  all_goals first
    | exact CandStep.refl cfg s opens
    | (refine CandStep.rebase ?_ (updateCandidateCand cfg _ _ _ ?_ opens)
       · rfl
       · intro
         split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    | exact (CandStep.refl cfg s opens).subset (fun c mem => by
        simp only [NodeState.evict, NodeState.refund, HotLedger.filter, List.mem_filter] at mem
        exact mem.1)

theorem settleCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) (opens : Candidate → Prop) :
    CandStep (bounded := bounded) cfg s (s.settle cfg env v).state opens := by
  unfold NodeState.settle
  split
  · exact CandStep.refl cfg s opens
  · apply CandStep.ofTracks
    intro c' mem
    obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp mem
    refine ⟨c, cMem, ?_⟩
    split
    · exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem checkChannelErrorCandidates (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (t : Transition Empty) (failed : s.checkChannel cfg env h = .error t) :
    t.state.candidates = s.candidates := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at failed
  dsimp only at failed
  repeat' (split at failed <;> try contradiction)
  all_goals first
    | (cases failed; rfl)
    | (cases failed
       unfold NodeState.recordStaleWith
       simp only
       repeat' split
       all_goals first | rfl | exact appendAlertCandidates cfg _ _)

theorem runCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    CandStep (bounded := bounded) cfg s (Node.run cfg s env action).state (OpensBy (Node.run cfg s env action).state) := by
  cases action with
  | acquireSpendToken t => exact (CandStep.refl cfg s _).same (acquireCandidates cfg s t)
  | releaseSpendToken t => exact (CandStep.refl cfg s _).same rfl
  | ingressSpend token req =>
    simp only [Node.run]
    split
    · exact CandStep.refl cfg s _
    · exact (ingressSpendCand cfg s env token req).free _
  | ingressRefresh req => exact (ingressRefreshCand cfg s env req).free _
  | rulingSpend token req phase =>
    cases phase
    · exact (beginRulingCand cfg s env token req).free _
    · exact (endRulingCand cfg s env token req false).free _
    · exact (endRulingCand cfg s env token req true).free _
  | completeAlternate claim unwind => exact completeAlternateCand cfg s env claim unwind
  | receiveRelay header req token =>
    simp only [Node.run, Node.runRelay]
    split
    · rename_i next ok
      exact CandStep.rebase (checkChannelCandidates cfg s env header next ok)
        (receiveRelayCand cfg next env header.peer req token)
    · rename_i denied eq
      have same := checkChannelErrorCandidates cfg s env header denied eq
      split
      · exact CandStep.rebase same (staleRelayCand cfg denied.state env header req token)
      · exact (CandStep.refl cfg s _).same same
  | deadlineTick => exact (CandStep.refl cfg s _).same rfl
  | poisonLatch => exact CandStep.refl cfg s _
  | authorizePartial member mode =>
    exact (CandStep.refl cfg s _).same ((authorizeCandidates cfg _ env member mode).trans
      (retirementCandidates s env.preflight))
  | dispatchPartial id => exact (CandStep.refl cfg s _).same (dispatchCandidates s env id)
  | dispatchRelay nonce => exact (CandStep.refl cfg s _).same (dispatchRelayCandidates s env nonce)
  | receivePartial header msg =>
    simp only [Node.run]
    split
    · rename_i next ok
      exact CandStep.rebase (checkChannelCandidates cfg s env header next ok)
        (storePartialCand cfg next env header.peer msg _)
    · exact (CandStep.refl cfg s _).same (checkChannelErrorCandidates cfg s env header _ ‹_›)
  | proposeAssemble member => exact (CandStep.refl cfg s _).same (proposeCandidates cfg s env member)
  | handoffEffect id =>
    exact CandStep.rebase (retirementCandidates s env.preflight) (handoffCand cfg _ env id _)
  | observeSettlement tx => exact settleCand cfg s env tx _
  | prunePass =>
    exact (CandStep.refl cfg s _).subset (fun c mem => by
      have kept := pruneCandidates cfg (s.retirementPass env.preflight) env c mem
      simpa using kept)
  | recordAlert tx point script =>
    exact (CandStep.refl cfg s _).same (recordWatchCandidates cfg s env tx point script)
  | pending | events _ | health => exact CandStep.refl cfg s _

theorem retainFailedRelayKeeps (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).candidates = s.candidates ∧
      (s.retainFailedRelay env effects).intents = s.intents ∧
      (s.retainFailedRelay env effects).armed = s.armed := by
  unfold NodeState.retainFailedRelay
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem finishCand {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) (effects : List Effect)
    (t : Transition Effect) (step : CandStep (bounded := bounded) cfg s t.state (OpensBy t.state)) :
    let final := Node.commitLatches s ((Node.commitLedger cfg s t).state.retainFailedRelay env effects) env action
    CandStep (bounded := bounded) cfg s final (OpensBy final) := by
  intro final
  have ledger : CandStep (bounded := bounded) cfg s (Node.commitLedger cfg s t).state (OpensBy (Node.commitLedger cfg s t).state) := by
    unfold Node.commitLedger
    split
    · exact step
    · exact CandStep.refl cfg s _
  obtain ⟨cands, intents, armed⟩ := retainFailedRelayKeeps (Node.commitLedger cfg s t).state env effects
  refine (ledger.same ?_).weaken ?_
  · exact cands
  · intro c opens
    rcases opens with armedBefore | intent
    · refine .inl ?_
      change (s.armed || _) = true
      rw [armed, armedBefore, Bool.or_true]
    · refine .inr ?_
      change ((Node.commitLedger cfg s t).state.retainFailedRelay env effects).intents.any _ = true
      rw [intents]
      exact intent

theorem stepCandWith {bounded : Bool} (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    CandStep (bounded := bounded) cfg s (Node.step cfg s env action).state (OpensBy (Node.step cfg s env action).state) := by
  unfold Node.step Node.stepWith
  simp only
  apply finishCand
  split
  · exact (CandStep.refl cfg s _).same (by split <;> rfl)
  · exact runCand cfg s _ action

theorem stepCand (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    CandStep cfg s (Node.step cfg s env action).state (OpensBy (Node.step cfg s env action).state) :=
  stepCandWith cfg s env action

end S25
