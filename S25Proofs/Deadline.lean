prelude
import S25Proofs.Threshold

namespace S25

/-- What a candidate keeps for as long as it is resident: its generation, its checked member,
its pair, its schedule and the shares signed at registration. -/
def Candidate.stamp (c : Candidate) : Nat × CheckedTx × Option Digest × Nat × Nat × List Share :=
  (c.gen, c.checked, c.pairSibling, c.fireAt, c.reservedAt, c.withheldShare)

/-- The part of a node's state the deadline theorems read. -/
structure ScheduleView where
  armed : Bool
  overlayDeadline : Nat
  ratchet : Nat
  coordHighWater : Nat
  chanHighWater : Nat
  generation : Nat
  candidates : List Candidate

def NodeState.sched (s : NodeState) : ScheduleView :=
  ⟨s.armed, s.overlayDeadline, s.ratchet, s.coordHighWater, s.chanHighWater, s.generation, s.candidates⟩

/-- Generations are bounded by the counter, one generation names one registration, and every
withheld share is the node's own. -/
def GenInv (cfg : Config) (v : ScheduleView) : Prop :=
  (∀ c ∈ v.candidates, c.gen ≤ v.generation) ∧
    (∀ c ∈ v.candidates, ∀ d ∈ v.candidates, c.gen = d.gen → c.stamp = d.stamp) ∧
    ∀ c ∈ v.candidates, ∀ share ∈ c.withheldShare, share.signer = cfg.member.signer

/-- One transition only tightens the schedule: the three high-water marks never fall, an armed
node stays armed, its deadline moves no later than the present, and a resident candidate keeps
its stamp. -/
structure Tightens (cfg : Config) (a b : ScheduleView) : Prop where
  ratchet : a.ratchet ≤ b.ratchet
  coord : a.coordHighWater ≤ b.coordHighWater
  chan : a.chanHighWater ≤ b.chanHighWater
  armed : a.armed = true → b.armed = true
  deadline : a.armed = true → b.overlayDeadline ≤ max a.overlayDeadline b.ratchet
  generation : a.generation ≤ b.generation
  residents : ∀ c' ∈ b.candidates, (∃ c ∈ a.candidates, c.stamp = c'.stamp) ∨ a.generation < c'.gen
  inv : GenInv cfg a → GenInv cfg b

theorem Candidate.stampGen {c d : Candidate} (eq : c.stamp = d.stamp) : c.gen = d.gen :=
  congrArg (·.1) eq

theorem Candidate.stampShares {c d : Candidate} (eq : c.stamp = d.stamp) :
    c.withheldShare = d.withheldShare :=
  congrArg (·.2.2.2.2.2) eq

theorem GenInv.tracks {cfg : Config} {a b : ScheduleView} (inv : GenInv cfg a)
    (generation : a.generation ≤ b.generation)
    (kept : ∀ c' ∈ b.candidates, ∃ c ∈ a.candidates, c.stamp = c'.stamp) : GenInv cfg b := by
  obtain ⟨bounded, unique, own⟩ := inv
  refine ⟨?_, ?_, ?_⟩
  · intro c' mem
    obtain ⟨c, cMem, eq⟩ := kept c' mem
    exact Candidate.stampGen eq ▸ Nat.le_trans (bounded c cMem) generation
  · intro c' cMem d' dMem same
    obtain ⟨c, cOld, cEq⟩ := kept c' cMem
    obtain ⟨d, dOld, dEq⟩ := kept d' dMem
    have gens : c.gen = d.gen := by rw [Candidate.stampGen cEq, Candidate.stampGen dEq, same]
    rw [← cEq, ← dEq]
    exact unique c cOld d dOld gens
  · intro c' mem
    obtain ⟨c, cMem, eq⟩ := kept c' mem
    rw [← Candidate.stampShares eq]
    exact own c cMem

theorem Tightens.refl (cfg : Config) (a : ScheduleView) : Tightens cfg a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id, fun _ => Nat.le_max_left _ _, Nat.le_refl _,
    fun c mem => .inl ⟨c, mem, rfl⟩, id⟩

theorem Tightens.trans {cfg : Config} {a b c : ScheduleView} (first : Tightens cfg a b)
    (second : Tightens cfg b c) : Tightens cfg a c where
  ratchet := Nat.le_trans first.ratchet second.ratchet
  coord := Nat.le_trans first.coord second.coord
  chan := Nat.le_trans first.chan second.chan
  armed := fun h => second.armed (first.armed h)
  deadline := fun h => by
    have one := first.deadline h
    have two := second.deadline (first.armed h)
    have up := second.ratchet
    omega
  generation := Nat.le_trans first.generation second.generation
  residents := fun c' mem => by
    rcases second.residents c' mem with ⟨mid, midMem, eq⟩ | fresh
    · rcases first.residents mid midMem with ⟨old, oldMem, eq'⟩ | fresh
      · exact .inl ⟨old, oldMem, eq'.trans eq⟩
      · exact .inr (Candidate.stampGen eq ▸ fresh)
    · exact .inr (Nat.lt_of_le_of_lt first.generation fresh)
  inv := fun h => second.inv (first.inv h)

theorem Tightens.same {cfg : Config} {a b c : ScheduleView} (step : Tightens cfg a b) (eq : c = b) :
    Tightens cfg a c :=
  eq ▸ step

theorem Tightens.rebase {cfg : Config} {a a' b : ScheduleView} (eq : a' = a)
    (step : Tightens cfg a' b) : Tightens cfg a b :=
  eq ▸ step

/-- A transition that leaves the clocks and the latch alone and keeps, drops or relabels
residents without touching a stamp. -/
theorem Tightens.keeps {cfg : Config} {s t : NodeState}
    (fields : t.armed = s.armed ∧ t.overlayDeadline = s.overlayDeadline ∧ t.ratchet = s.ratchet ∧
      t.coordHighWater = s.coordHighWater ∧ t.chanHighWater = s.chanHighWater ∧
      t.generation = s.generation)
    (kept : ∀ c' ∈ t.candidates, ∃ c ∈ s.candidates, c.stamp = c'.stamp) :
    Tightens cfg s.sched t.sched := by
  obtain ⟨armed, deadline, ratchet, coord, chan, generation⟩ := fields
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c' mem => .inl (kept c' mem), fun inv => inv.tracks ?_ kept⟩
  all_goals simp only [NodeState.sched]
  · exact Nat.le_of_eq ratchet.symm
  · exact Nat.le_of_eq coord.symm
  · exact Nat.le_of_eq chan.symm
  · exact fun h => armed ▸ h
  · intro _
    rw [deadline]
    exact Nat.le_max_left _ _
  · exact Nat.le_of_eq generation.symm
  · exact Nat.le_of_eq generation.symm

/-- A registration: new residents take generations above the old counter, sign with the node's
own key and are told apart by generation. -/
theorem Tightens.register {cfg : Config} {s t : NodeState} (new : List Candidate)
    (fields : t.armed = s.armed ∧ t.overlayDeadline = s.overlayDeadline ∧ t.ratchet = s.ratchet ∧
      t.coordHighWater = s.coordHighWater ∧ t.chanHighWater = s.chanHighWater)
    (cands : t.candidates = new ++ s.candidates)
    (fresh : ∀ c ∈ new, s.generation < c.gen ∧ c.gen ≤ t.generation ∧
      ∀ share ∈ c.withheldShare, share.signer = cfg.member.signer)
    (distinct : ∀ c ∈ new, ∀ d ∈ new, c.gen = d.gen → c.stamp = d.stamp)
    (generation : s.generation ≤ t.generation) : Tightens cfg s.sched t.sched := by
  obtain ⟨armed, deadline, ratchet, coord, chan⟩ := fields
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [NodeState.sched]
  · exact Nat.le_of_eq ratchet.symm
  · exact Nat.le_of_eq coord.symm
  · exact Nat.le_of_eq chan.symm
  · exact fun h => armed ▸ h
  · intro _
    rw [deadline]
    exact Nat.le_max_left _ _
  · exact generation
  · intro c' mem
    rw [cands] at mem
    rcases List.mem_append.mp mem with added | old
    · exact .inr (fresh c' added).1
    · exact .inl ⟨c', old, rfl⟩
  · rintro ⟨bounded, unique, own⟩
    simp only [GenInv] at bounded unique own ⊢
    rw [cands]
    refine ⟨?_, ?_, ?_⟩
    · intro c mem
      rcases List.mem_append.mp mem with added | old
      · exact (fresh c added).2.1
      · exact Nat.le_trans (bounded c old) generation
    · intro c cMem d dMem same
      rcases List.mem_append.mp cMem with cNew | cOld <;> rcases List.mem_append.mp dMem with dNew | dOld
      · exact distinct c cNew d dNew same
      · have := (fresh c cNew).1
        have := bounded d dOld
        omega
      · have := (fresh d dNew).1
        have := bounded c cOld
        omega
      · exact unique c cOld d dOld same
    · intro c mem
      rcases List.mem_append.mp mem with added | old
      · exact (fresh c added).2.2
      · exact own c old

theorem Tightens.resident {cfg : Config} {a b : ScheduleView} (step : Tightens cfg a b)
    (inv : GenInv cfg a) {c c' : Candidate} (before : c ∈ a.candidates) (after : c' ∈ b.candidates)
    (same : c.gen = c'.gen) : c.stamp = c'.stamp := by
  rcases step.residents c' after with ⟨old, oldMem, eq⟩ | fresh
  · exact (inv.2.1 c before old oldMem (same.trans (Candidate.stampGen eq).symm)).trans eq
  · have := inv.1 c before
    omega

theorem foldlMaxGe {α : Type} (f : α → Nat) (items : List α) (start : Nat) :
    start ≤ items.foldl (fun w n => max w (f n)) start := by
  induction items generalizing start with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem signedOwn (cfg : Config) (c : CheckedTx) (shares : List Share)
    (ok : NodeState.signed cfg c = some shares) :
    ∀ share ∈ shares, share.signer = cfg.member.signer := by
  intro share mem
  obtain ⟨⟨fact, idx⟩, _, made⟩ := mapMSome _ _ _ ok share mem
  simp only [bind, Option.bind] at made
  split at made
  · contradiction
  · simp only at made
    split at made
    · cases made
      rfl
    · contradiction

@[simp] theorem publishSpendSched (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stage propagate : Bool) :
    (s.publishSpend cfg req i reply stage propagate).state.sched = s.sched := by
  unfold NodeState.publishSpend
  dsimp only
  split <;> rfl

@[simp] theorem reserveSlotSched (s : NodeState) (hot escape : Digest) :
    (s.reserveSlot hot escape).sched = s.sched := by
  unfold NodeState.reserveSlot
  split <;> rfl

@[simp] theorem evaluatedSched (s : NodeState) (key : ReplayKey) (peers : Nat) : (s.evaluated key peers).sched = s.sched := by
  unfold NodeState.evaluated
  split <;> rfl

@[simp] theorem addReplaySched (s : NodeState) (key : ReplayKey) (pair : Option (Digest × Digest))
    (reply : Reply) : (s.addReplay key pair reply).sched = s.sched := rfl

@[simp] theorem retainMembersSched (s : NodeState) (members : List CheckedTx) :
    (s.retainMembers members).sched = s.sched := rfl

@[simp] theorem releaseTokenSched (s : NodeState) (t : SpendToken) : (s.releaseToken t).sched = s.sched := rfl

@[simp] theorem putIntentSched (s : NodeState) (i : HolderIntent) : (s.putIntent i).sched = s.sched := rfl

@[simp] theorem retirementSched (s : NodeState) (v : ChainView) : (s.retirementPass v).sched = s.sched := by
  unfold NodeState.retirementPass
  split <;> rfl

theorem pruneTightens (cfg : Config) (s : NodeState) (env : StepEnv) :
    Tightens cfg s.sched (s.prune cfg env).sched :=
  Tightens.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun c mem => ⟨c, pruneCandidates cfg s env c mem, rfl⟩)

theorem acceptanceScheduleTightens (cfg : Config) (s : NodeState) (now : Nat) (hot : Option Candidate) :
    Tightens cfg s.sched (s.acceptanceSchedule cfg now hot).sched := by
  refine ⟨Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, id, ?_, Nat.le_refl _,
    fun c mem => .inl ⟨c, mem, rfl⟩, id⟩
  intro _
  simp only [NodeState.sched, NodeState.acceptanceSchedule, NodeState.refreshWindows]
  split
  · split <;> omega
  · omega

theorem holderDecisionTightens (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent) :
    Tightens cfg s.sched (s.holderDecision cfg now i).sched := by
  have kept : ∀ c' ∈ (s.holderDecision cfg now i).candidates, ∃ c ∈ s.candidates, c.stamp = c'.stamp := by
    intro c' mem
    obtain ⟨c, cMem, made⟩ := holderDecisionCandidates cfg s now i c' mem
    rcases made with rfl | ⟨rfl, _⟩
    · exact ⟨c', cMem, rfl⟩
    · exact ⟨c, cMem, rfl⟩
  refine ⟨Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, ?_, ?_, Nat.le_refl _,
    fun c mem => .inl (kept c mem), fun inv => inv.tracks (Nat.le_refl _) kept⟩
  · intro armed
    simp only [NodeState.sched] at armed
    simp [NodeState.sched, holderDecisionEq, NodeState.putIntent, NodeState.refreshWindows, armed]
  · intro armed
    simp only [NodeState.sched] at armed
    simp only [NodeState.sched, holderDecisionEq, NodeState.putIntent, NodeState.refreshWindows,
      armed, ite_true]
    omega

theorem admitNonceTightens (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request)
    (admitted : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env r = .ok (admitted, n)) :
    Tightens cfg s.sched admitted.sched := by
  unfold NodeState.admitNonce at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' (split at ok <;> try contradiction)
  all_goals
    cases ok
    exact ⟨Nat.le_refl _, foldlMaxGe _ _ _, Nat.le_refl _, id, fun _ => Nat.le_max_left _ _,
      Nat.le_refl _, fun c mem => .inl ⟨c, mem, rfl⟩, id⟩

theorem appendAlertWithSched (s : NodeState) (capacity : Nat) (event : Alert) :
    (s.appendAlertWith capacity event).sched = s.sched := by
  unfold NodeState.appendAlertWith
  split <;> rfl

theorem recordStaleWithSched (s : NodeState) (capacity peer water : Nat) (skew : Int) :
    (s.recordStaleWith capacity peer water skew).sched = s.sched := by
  unfold NodeState.recordStaleWith
  simp only
  repeat' split
  all_goals first | rfl | exact appendAlertWithSched _ _ _

theorem Tightens.water {cfg : Config} {s t : NodeState} (water : Nat) (raised : s.chanHighWater ≤ water)
    (eq : t.sched = { s.sched with chanHighWater := water }) : Tightens cfg s.sched t.sched := by
  rw [eq]
  exact ⟨Nat.le_refl _, Nat.le_refl _, raised, id, fun _ => Nat.le_max_left _ _, Nat.le_refl _,
    fun c mem => .inl ⟨c, mem, rfl⟩, id⟩

theorem checkChannelTightens (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (next : NodeState) (ok : s.checkChannel cfg env h = .ok next) : Tightens cfg s.sched next.sched := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals
    cases ok
    exact Tightens.water _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) rfl

theorem checkChannelErrorTightens (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (t : Transition Empty) (failed : s.checkChannel cfg env h = .error t) :
    Tightens cfg s.sched t.state.sched := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at failed
  dsimp only at failed
  repeat' (split at failed <;> try contradiction)
  all_goals
    cases failed
    first
      | exact Tightens.refl cfg _
      | exact Tightens.water _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) rfl
      | exact Tightens.water _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
          (recordStaleWithSched _ _ _ _ _)

macro "sched_same" : tactic => `(tactic| (
  refine Tightens.same (Tightens.refl _ _) ?_
  simp only [idPure, idBind, publishSpendSched, reserveSlotSched, addReplaySched, refuseState,
    retainMembersSched, evaluatedSched, relayState, releaseTokenSched, putIntentSched]
  done))

theorem registerSpendTightens (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation) :
    Tightens cfg s.sched (s.registerSpend cfg env req i hot escape charges).state.sched := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | sched_same
    | (simp only [idPure, publishSpendSched]
       exact Tightens.rebase (addReplaySched _ _ _ _) (acceptanceScheduleTightens _ _ _ _))
    | skip
  all_goals
    have hotOwn := signedOwn cfg hot _ ‹NodeState.signed cfg hot = some _›
    have escapeOwn := signedOwn cfg escape _ ‹NodeState.signed cfg escape = some _›
    simp only [idPure, publishSpendSched]
    refine Tightens.trans ?_ (acceptanceScheduleTightens _ _ _ _)
    rw [addReplaySched, reserveSlotSched, retainMembersSched]
    refine Tightens.register [_, _] ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?fresh ?distinct (Nat.le_add_right _ _)
    case fresh =>
      intro c mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨Nat.lt_succ_self _, Nat.le_succ _, hotOwn⟩
      · exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self _), Nat.le_refl _, escapeOwn⟩
    case distinct =>
      intro c cMem d dMem same
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at cMem dMem
      rcases cMem with rfl | rfl <;> rcases dMem with rfl | rfl
      · rfl
      · simp at same
      · simp at same
      · rfl

theorem freshSpendTightens (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) : Tightens cfg s.sched (s.freshSpend cfg env req i).state.sched := by
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | sched_same
    | (simp only [idPure, publishSpendSched, reserveSlotSched, addReplaySched, evaluatedSched]
       exact pruneTightens _ _ _)
    | skip
  all_goals
    simp only [idPure]
    refine Tightens.trans ?_ (registerSpendTightens _ _ _ _ _ _ _ _)
    first
      | exact pruneTightens _ _ _
      | exact (pruneTightens _ _ _).same (evaluatedSched _ _ _)

theorem ruleSpendTightens (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (pin : PinVerdict) : Tightens cfg s.sched (s.ruleSpend cfg env req i pin).state.sched := by
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | sched_same
    | (simp only [idPure, publishSpendSched]
       exact acceptanceScheduleTightens _ _ _ _)
    | (simp only [idPure]
       exact freshSpendTightens _ _ _ _ _)

theorem spendOwnerTightens (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) :
    Tightens cfg s.sched (s.spendOwner cfg env req).state.sched := by
  unfold NodeState.spendOwner NodeState.spendOwnerWith
  split
  · exact Tightens.refl cfg _
  · rename_i admitted nonce ok
    refine (admitNonceTightens cfg s env _ admitted nonce ok).trans ?_
    simp only [Id.run]
    repeat' split
    all_goals first
      | sched_same
      | (simp only [idPure]
         exact ruleSpendTightens _ _ _ _ _ _)

theorem ingressSpendTightens (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : Tightens cfg s.sched (s.ingressSpend cfg env token req).state.sched := by
  unfold NodeState.ingressSpend
  split
  · exact Tightens.refl cfg _
  · exact (spendOwnerTightens cfg s env req).same rfl

theorem registerRefreshTightens (cfg : Config) (s : NodeState) (reg : StepEnv) (req : RefreshRequest) :
    Tightens cfg s.sched (s.registerRefresh cfg reg req).state.sched := by
  unfold NodeState.registerRefresh
  simp only [Id.run]
  repeat' split
  all_goals first
    | sched_same
    | skip
  all_goals
    have own := signedOwn cfg _ _ ‹NodeState.signed cfg _ = some _›
    simp only [idPure, relayState, addReplaySched, retainMembersSched]
    have fresh : ∀ (base : NodeState) (c : Candidate), c.gen = base.generation + 1 →
        (∀ share ∈ c.withheldShare, share.signer = cfg.member.signer) →
        ∀ d ∈ [c], base.generation < d.gen ∧ d.gen ≤ base.generation + 1 ∧
          ∀ share ∈ d.withheldShare, share.signer = cfg.member.signer := by
      intro base c gen shares d mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      subst mem
      exact ⟨gen ▸ Nat.lt_succ_self _, Nat.le_of_eq gen, shares⟩
    have distinct : ∀ (c : Candidate), ∀ a ∈ [c], ∀ b ∈ [c], a.gen = b.gen → a.stamp = b.stamp := by
      intro c a aMem b bMem _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at aMem bMem
      rw [aMem, bMem]
    first
      | exact Tightens.register [_] ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fresh _ _ rfl own) (distinct _)
          (Nat.le_succ _)
      | exact Tightens.rebase (evaluatedSched _ _ _)
          (Tightens.register [_] ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fresh _ _ rfl own) (distinct _) (Nat.le_succ _))

theorem ingressRefreshTightens (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest) :
    Tightens cfg s.sched (s.ingressRefresh cfg env req).state.sched := by
  unfold NodeState.ingressRefresh
  split
  · exact Tightens.refl cfg _
  · rename_i admitted nonce ok
    refine (admitNonceTightens cfg s env _ admitted nonce ok).trans ?_
    simp only [Id.run]
    repeat' split
    all_goals first
      | sched_same
      | (simp only [idPure]
         exact (pruneTightens _ _ _).trans (registerRefreshTightens _ _ _ _))

theorem countHolderTightens (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (key : CarrierKey) (t : NodeState) (counted : s.countHolder cfg env peer key = some t) :
    Tightens cfg s.sched t.sched := by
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
           | exact holderDecisionTightens cfg s _ _
           | exact (Tightens.refl cfg _).same rfl)

theorem confirmCarrierTightens (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (key : CarrierKey) :
    Tightens cfg s.sched (s.confirmCarrier cfg env receipt key).state.sched := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · exact Tightens.refl cfg _
  · split
    · exact Tightens.refl cfg _
    · exact countHolderTightens cfg s env receipt.peer key _ ‹_›

theorem finishCarrierReceiptTightens (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (stale : Bool) (v : CarrierLookup) :
    Tightens cfg s.sched (s.finishCarrierReceipt cfg env receipt stale v).state.sched := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | exact Tightens.refl cfg _ | skip
  split
  · exact Tightens.refl cfg _
  · exact confirmCarrierTightens cfg s _ _ _

theorem startAlternateSched (cfg : Config) (s : NodeState) (receipt : CarrierReceipt)
    (key : CarrierKey) (owner : SpendToken) (req : SpendRequest) (outer : Bool) :
    (s.startAlternate cfg receipt key owner req outer).state.sched = s.sched := by
  unfold NodeState.startAlternate
  simp only [Id.run, idPure]
  repeat' split
  all_goals rfl

theorem resolveCarrierTightens (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (stale : Bool) :
    Tightens cfg s.sched (s.resolveCarrier cfg env peer req token stale).state.sched := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · exact (Tightens.refl cfg _).same (startAlternateSched cfg s _ _ _ _ _)
  · exact finishCarrierReceiptTightens cfg s _ _ _ _

theorem completeAlternateTightens (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) :
    Tightens cfg s.sched (s.completeAlternate cfg env claim unwind).state.sched := by
  unfold NodeState.completeAlternate
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure])
  all_goals first
    | (refine Tightens.rebase ?_ (finishCarrierReceiptTightens cfg _ _ _ _ _)
       rfl)
    | exact (Tightens.refl cfg _).same rfl

theorem acquireSched (cfg : Config) (s : NodeState) (token : SpendToken) :
    (s.acquire cfg token).state.sched = s.sched := by
  unfold NodeState.acquire
  simp only
  repeat' split
  all_goals rfl

theorem receiveRelayTightens (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : Request) (token : SpendToken) :
    Tightens cfg s.sched (s.receiveRelay cfg env peer req token).state.sched := by
  cases req with
  | refresh r => exact ingressRefreshTightens cfg s env r
  | spend r =>
    unfold NodeState.receiveRelay NodeState.relaySpend
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, Transition.withoutEffects]
    all_goals first
      | (refine Tightens.rebase ?_ (resolveCarrierTightens cfg (s.releaseToken token) env peer r token false)
         rfl)
      | exact (Tightens.refl cfg _).same rfl
      | exact (Tightens.refl cfg _).same (acquireSched cfg s token)
      | exact (ingressSpendTightens cfg s env token r).trans (resolveCarrierTightens cfg _ _ peer r token false)
      | exact (Tightens.rebase (acquireSched cfg s token) (ingressSpendTightens cfg _ env token r)).trans
          (resolveCarrierTightens cfg _ _ peer r token false)

theorem staleRelayTightens (cfg : Config) (s : NodeState) (env : StepEnv) (header : ChannelHeader)
    (req : Request) (token : SpendToken) :
    Tightens cfg s.sched (s.staleRelay cfg env header req token).state.sched := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · exact resolveCarrierTightens cfg s env _ _ _ true
    · exact Tightens.refl cfg _
  · exact Tightens.refl cfg _

theorem beginRulingTightens (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : Tightens cfg s.sched (s.beginRuling cfg env token req).state.sched := by
  unfold NodeState.beginRuling
  simp only [Id.run]
  split
  · exact Tightens.refl cfg _
  · split
    · exact (Tightens.refl cfg _).same rfl
    · rename_i admitted n ok
      refine (admitNonceTightens cfg s env _ admitted n ok).trans ?_
      simp only [idPure]
      repeat' split
      all_goals exact (Tightens.refl cfg _).same rfl

theorem endRulingTightens (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) (unwind : Bool) :
    Tightens cfg s.sched (s.endRuling cfg env token req unwind).state.sched := by
  unfold NodeState.endRuling NodeState.endRulingWith
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure])
  all_goals first
    | (refine Tightens.rebase ?_ (ruleSpendTightens cfg _ _ _ _ _)
       rfl)
    | exact (Tightens.refl cfg _).same rfl

theorem updateCandidateTightens (cfg : Config) (s : NodeState) (id : Digest) (f : Candidate → Candidate)
    (keeps : ∀ c, (f c).stamp = c.stamp) : Tightens cfg s.sched (s.updateCandidate id f).sched :=
  Tightens.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun c' mem => by
    obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp mem
    refine ⟨c, cMem, ?_⟩
    split
    · exact (keeps c).symm
    · rfl)

theorem evictTightens (cfg : Config) (s : NodeState) (id : Digest) (rawWall : Nat) :
    Tightens cfg s.sched (s.evict id rawWall).sched :=
  Tightens.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun c mem => by
    simp only [NodeState.evict, NodeState.refund, HotLedger.filter, List.mem_filter] at mem
    exact ⟨c, mem.1, rfl⟩)

theorem authorizeSched (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest)
    (mode : PartialMode) : (s.authorize cfg env member mode).state.sched = s.sched := by
  unfold NodeState.authorize NodeState.commitPartialAuthority
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem dispatchSched (s : NodeState) (env : StepEnv) (id : Nat) : (s.dispatch env id).state.sched = s.sched := by
  unfold NodeState.dispatch
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem dispatchRelaySched (s : NodeState) (env : StepEnv) (nonce : Nonce) :
    (s.dispatchRelay env nonce).state.sched = s.sched := by
  unfold NodeState.dispatchRelay
  simp only
  repeat' split
  all_goals rfl

theorem proposeSched (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) :
    (s.propose cfg env member).state.sched = s.sched := by
  unfold NodeState.propose
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem recordWatchSched (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx)
    (point : Outpoint) (script : Bytes) : (s.recordWatch cfg env v point script).state.sched = s.sched := by
  unfold NodeState.recordWatch
  simp only
  repeat' split
  all_goals first | rfl | exact appendAlertWithSched s _ _

theorem handoffTightens (cfg : Config) (s : NodeState) (env : StepEnv) (id : Nat) :
    Tightens cfg s.sched (s.handoff cfg env id).state.sched := by
  unfold NodeState.handoff
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, refuseState]
  all_goals first
    | exact Tightens.refl cfg _
    | exact (Tightens.refl cfg _).same rfl
    | (refine Tightens.rebase ?_ (updateCandidateTightens cfg _ _ _ (fun _ => rfl))
       rfl)

theorem storePartialTightens (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (msg : PartialMessage) : Tightens cfg s.sched (s.storePartial cfg env peer msg).state.sched := by
  unfold NodeState.storePartial
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, refuseState]
  all_goals first
    | exact Tightens.refl cfg _
    | exact evictTightens cfg s _ _
    | (refine updateCandidateTightens cfg _ _ _ ?_
       intro
       split <;> rfl)

theorem settleTightens (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) :
    Tightens cfg s.sched (s.settle cfg env v).state.sched := by
  unfold NodeState.settle
  split
  · exact Tightens.refl cfg _
  · refine Tightens.keeps ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    intro c' mem
    obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp mem
    refine ⟨c, cMem, ?_⟩
    split <;> rfl

theorem runTightens (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    Tightens cfg s.sched (Node.run cfg s env action).state.sched := by
  cases action with
  | acquireSpendToken t => exact (Tightens.refl cfg _).same (acquireSched cfg s t)
  | releaseSpendToken t => exact (Tightens.refl cfg _).same rfl
  | ingressSpend token req =>
    simp only [Node.run]
    split
    · exact Tightens.refl cfg _
    · exact ingressSpendTightens cfg s env token req
  | ingressRefresh req => exact ingressRefreshTightens cfg s env req
  | rulingSpend token req phase =>
    cases phase
    · exact beginRulingTightens cfg s env token req
    · exact endRulingTightens cfg s env token req false
    · exact endRulingTightens cfg s env token req true
  | completeAlternate claim unwind => exact completeAlternateTightens cfg s env claim unwind
  | receiveRelay header req token =>
    simp only [Node.run, Node.runRelay]
    split
    · rename_i next ok
      exact (checkChannelTightens cfg s env header next ok).trans
        (receiveRelayTightens cfg next env header.peer req token)
    · rename_i denied eq
      have first := checkChannelErrorTightens cfg s env header denied eq
      split
      · exact first.trans (staleRelayTightens cfg denied.state env header req token)
      · exact first
  | deadlineTick => exact (Tightens.refl cfg _).same rfl
  | poisonLatch => exact Tightens.refl cfg _
  | authorizePartial member mode =>
    exact (Tightens.refl cfg _).same ((authorizeSched cfg _ env member mode).trans
      (retirementSched s env.preflight))
  | dispatchPartial id => exact (Tightens.refl cfg _).same (dispatchSched s env id)
  | dispatchRelay nonce => exact (Tightens.refl cfg _).same (dispatchRelaySched s env nonce)
  | receivePartial header msg =>
    simp only [Node.run]
    split
    · rename_i next ok
      exact (checkChannelTightens cfg s env header next ok).trans
        (storePartialTightens cfg next env header.peer msg)
    · exact checkChannelErrorTightens cfg s env header _ ‹_›
  | proposeAssemble member => exact (Tightens.refl cfg _).same (proposeSched cfg s env member)
  | handoffEffect id =>
    exact Tightens.rebase (retirementSched s env.preflight) (handoffTightens cfg _ env id)
  | observeSettlement tx => exact settleTightens cfg s env tx
  | prunePass =>
    exact Tightens.rebase (retirementSched s env.preflight) (pruneTightens cfg _ env)
  | recordAlert tx point script =>
    exact (Tightens.refl cfg _).same (recordWatchSched cfg s env tx point script)
  | pending | events _ | health => exact Tightens.refl cfg _

theorem retainFailedRelaySched (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).sched = s.sched := by
  unfold NodeState.retainFailedRelay
  simp only
  repeat' split
  all_goals rfl

theorem Tightens.latch {cfg : Config} {a b : ScheduleView} (step : Tightens cfg a b) :
    Tightens cfg a { b with armed := a.armed || b.armed } :=
  ⟨step.ratchet, step.coord, step.chan, fun h => by simp [h], step.deadline, step.generation,
    step.residents, step.inv⟩

theorem finishTightens (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (effects : List Effect) (t : Transition Effect) (step : Tightens cfg s.sched t.state.sched) :
    Tightens cfg s.sched
      (Node.commitLatches s ((Node.commitLedger cfg s t).state.retainFailedRelay env effects) env action).sched := by
  have ledger : Tightens cfg s.sched (Node.commitLedger cfg s t).state.sched := by
    unfold Node.commitLedger
    split
    · exact step
    · exact Tightens.refl cfg _
  exact (ledger.same (retainFailedRelaySched _ env effects)).latch

/-- Every step of the node only tightens its schedule. -/
theorem stepTightens (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    Tightens cfg s.sched (Node.step cfg s env action).state.sched := by
  unfold Node.step Node.stepWith
  simp only
  apply finishTightens
  split
  · exact (Tightens.refl cfg _).same (by split <;> rfl)
  · exact runTightens cfg s _ action

/-- The state after a schedule of local steps, each under its own environment. -/
def stepsFrom (cfg : Config) (s : NodeState) (steps : List (StepEnv × Action)) : NodeState :=
  steps.foldl (fun state step => (Node.step cfg state step.1 step.2).state) s

theorem stepsTighten (cfg : Config) (s : NodeState) (steps : List (StepEnv × Action)) :
    Tightens cfg s.sched (stepsFrom cfg s steps).sched := by
  induction steps generalizing s with
  | nil => exact Tightens.refl cfg _
  | cons step rest ih => exact (stepTightens cfg s step.1 step.2).trans (ih _)

/-- No step lowers the deadline ratchet, the coordinator high-water mark or the channel
high-water mark, whatever the action and whatever clocks the environment reports. -/
theorem ratchetMonotone (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    let t := (Node.step cfg s env action).state
    s.ratchet ≤ t.ratchet ∧ s.coordHighWater ≤ t.coordHighWater ∧ s.chanHighWater ≤ t.chanHighWater :=
  let step := stepTightens cfg s env action
  ⟨step.ratchet, step.coord, step.chan⟩

/-- On an armed node a step leaves the Lockdown deadline no later than the larger of the old
deadline and the new ratchet. A peer or a coordinator can pull the deadline earlier. It can
never push it past the present. -/
theorem armedDeadlineNeverLater (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (armed : s.armed = true) :
    let t := (Node.step cfg s env action).state
    t.overlayDeadline ≤ max s.overlayDeadline t.ratchet :=
  (stepTightens cfg s env action).deadline armed

theorem Tightens.due {cfg : Config} {a b : ScheduleView} (step : Tightens cfg a b)
    (armed : a.armed = true) (due : a.overlayDeadline ≤ a.ratchet) :
    b.armed = true ∧ b.overlayDeadline ≤ b.ratchet := by
  have later := step.deadline armed
  have up := step.ratchet
  exact ⟨step.armed armed, by omega⟩

/-- A Lockdown that is due stays due: once an armed node's ratchet has reached its deadline,
both facts hold after every step. The ratchet is the node's own record, so a wall clock that
runs backwards afterwards changes neither.

Limit: a wall clock rolled back before the ratchet or any tick has reached the deadline is
the clock-fault family of `ADR-0026`. This theorem does not cover it. -/
theorem dueStaysDue (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (armed : s.armed = true) (due : s.overlayDeadline ≤ s.ratchet) :
    let t := (Node.step cfg s env action).state
    t.armed = true ∧ t.overlayDeadline ≤ t.ratchet :=
  (stepTightens cfg s env action).due armed due

/-- From a due state, and after any further steps, a deadline tick sets `lockedDown` under
every environment, a rolled-back wall clock included. -/
theorem dueTickLocks (cfg : Config) (s : NodeState) (steps : List (StepEnv × Action)) (env : StepEnv)
    (armed : s.armed = true) (due : s.overlayDeadline ≤ s.ratchet) :
    (Node.step cfg (stepsFrom cfg s steps) env .deadlineTick).state.lockedDown = true := by
  obtain ⟨stillArmed, stillDue⟩ := (stepsTighten cfg s steps).due armed due
  simp only [NodeState.sched] at stillArmed stillDue
  rw [tickLocks]
  have reached : (stepsFrom cfg s steps).overlayDeadline ≤
      max (stepsFrom cfg s steps).ratchet (env.effective (stepsFrom cfg s steps)).nowEff :=
    Nat.le_trans stillDue (Nat.le_max_left _ _)
  simp [NodeState.cutoff, stillArmed, reached]

/-- The schedule facts name the sealed member only, so a call's evidence leaves them as they are. -/
theorem Tightens.ofEvidence {cfg : Config} {a b : ScheduleView} (evidence : Evidence)
    (step : Tightens (cfg.withEvidence evidence) a b) : Tightens cfg a b :=
  ⟨step.ratchet, step.coord, step.chan, step.armed, step.deadline, step.generation, step.residents,
    step.inv⟩

/-- A commit only tightens the schedule when the work it commits does. -/
theorem stepWithTightens (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect)
    (work : Tightens cfg s.sched (advance (env.effective s)).state.sched) :
    Tightens cfg s.sched (Node.stepWith cfg s env action advance).state.sched := by
  unfold Node.stepWith
  simp only
  apply finishTightens
  split
  · exact (Tightens.refl cfg _).same (by split <;> rfl)
  · exact work

theorem beginRefreshTightens (cfg : Config) (s : NodeState) (env : StepEnv) (owner : SpendToken)
    (req : RefreshRequest) : Tightens cfg s.sched (s.beginRefresh cfg env owner req).state.sched := by
  unfold NodeState.beginRefresh
  try dsimp only
  split
  · exact Tightens.refl cfg _
  · rename_i admitted nonce ok
    refine (admitNonceTightens cfg s env _ admitted nonce ok).trans ?_
    repeat' split
    all_goals exact (Tightens.refl cfg _).same rfl

theorem endRefreshTightens (cfg : Config) (s : NodeState) (env : StepEnv) (owner : SpendToken)
    (req : RefreshRequest) (subordinated unwind : Bool) :
    Tightens cfg s.sched (s.endRefresh cfg env owner req subordinated unwind).state.sched := by
  unfold NodeState.endRefresh
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure])
  all_goals first
    | (refine Tightens.rebase ?_ ((pruneTightens cfg _ _).trans (registerRefreshTightens cfg _ _ _))
       rfl)
    | exact (Tightens.refl cfg _).same rfl

theorem markRelayedSched (s : NodeState) (row : RelayReservation) : (s.markRelayed row).sched = s.sched := by
  unfold NodeState.markRelayed
  split <;> rfl

/-- The work of every call only tightens the schedule: the full step, and each of the seven
split steps. -/
theorem advanceTightens (cfg : Config) (s : NodeState) (env : StepEnv) (call : NodeCall) :
    Tightens cfg s.sched (call.advance cfg s env).state.sched := by
  cases call with
  | step _ action => exact runTightens cfg s env action
  | channelGuard _ header _ _ =>
    simp only [NodeCall.advance]
    split
    · exact checkChannelTightens cfg s env header _ ‹_›
    · exact checkChannelErrorTightens cfg s env header _ ‹_›
  | admittedRelay _ header req token stale =>
    cases stale
    · exact receiveRelayTightens cfg s env header.peer req token
    · exact staleRelayTightens cfg s env header req token
  | admittedPartial _ header msg => exact storePartialTightens cfg s env header.peer msg
  | beginRefresh _ req owner => exact beginRefreshTightens cfg s env owner req
  | endRefresh _ req owner subordinated unwind =>
    exact endRefreshTightens cfg s env owner req subordinated unwind
  | releaseRelay _ row handedOff => exact (Tightens.refl cfg _).same rfl
  | markRelayed _ row => exact (Tightens.refl cfg _).same (markRelayedSched s row)

/-- Every call of the running node only tightens its schedule, whatever evidence it runs under. -/
theorem callTightens (cfg : Config) (s : NodeState) (evidence : Evidence) (call : NodeCall) :
    Tightens cfg s.sched (call.result (cfg.withEvidence evidence) s).state.sched := by
  rw [NodeCall.result_eq]
  exact (stepWithTightens (cfg.withEvidence evidence) s call.env call.action
    (call.advance (cfg.withEvidence evidence) s)
    (advanceTightens (cfg.withEvidence evidence) s _ call)).ofEvidence evidence

/-- Every direct write keeps the schedule: the clocks and the arming latch are untouched and a
resident keeps its stamp. -/
theorem writeTightens (cfg : Config) (s : NodeState) (write : NodeWrite) :
    Tightens cfg s.sched (write.apply s).sched := by
  obtain ⟨_, armed, deadline, ratchet, coord, chan, generation, _, residents⟩ := writeFrame s write
  refine Tightens.keeps ⟨armed, deadline, ratchet, coord, chan, generation⟩ ?_
  intro c' mem
  obtain ⟨c, cMem, same | marked⟩ := residents c' mem
  · subst same
    exact ⟨_, cMem, rfl⟩
  · subst marked
    exact ⟨c, cMem, rfl⟩

theorem reachableGenInv (cfg : Config) {s : NodeState} (reach : Reachable cfg s) : GenInv cfg s.sched := by
  induction reach with
  | initial =>
    refine ⟨?_, ?_, ?_⟩ <;> intro c mem <;> simp [NodeState.sched, Node.initial] at mem
  | call _ evidence call ih => exact (callTightens cfg _ evidence call).inv ih
  | write _ write _ ih => exact (writeTightens cfg _ write).inv ih

/-- Every share a reachable node withholds was signed with its own key. -/
theorem reachableOwnShares (cfg : Config) {s : NodeState} (reach : Reachable cfg s) :
    ∀ c ∈ s.candidates, ∀ share ∈ c.withheldShare, share.signer = cfg.member.signer :=
  (reachableGenInv cfg reach).2.2

theorem Candidate.stampSchedule {c c' : Candidate} (eq : c.stamp = c'.stamp) :
    c'.checked = c.checked ∧ c'.fireAt = c.fireAt ∧ c'.reservedAt = c.reservedAt ∧
      c'.pairSibling = c.pairSibling ∧ c'.withheldShare = c.withheldShare := by
  simp only [Candidate.stamp, Prod.mk.injEq] at eq
  obtain ⟨_, checked, pair, fire, reserved, shares⟩ := eq
  exact ⟨checked.symm, fire.symm, reserved.symm, pair.symm, shares.symm⟩

/-- A candidate still resident under the same generation after a step has the same checked
member, the same fire time and the same reservation time, and the same pair and shares. A
replay or a relay of a registered spend never restarts or shortens its schedule.

The state must be reachable: generations name one registration each only on states the node
itself produced. -/
theorem residentScheduleImmutable (cfg : Config) {s : NodeState} (reach : Reachable cfg s)
    (env : StepEnv) (action : Action) (c c' : Candidate) (before : c ∈ s.candidates)
    (after : c' ∈ (Node.step cfg s env action).state.candidates) (same : c.gen = c'.gen) :
    c'.checked = c.checked ∧ c'.fireAt = c.fireAt ∧ c'.reservedAt = c.reservedAt ∧
      c'.pairSibling = c.pairSibling ∧ c'.withheldShare = c.withheldShare :=
  Candidate.stampSchedule
    ((stepTightens cfg s env action).resident (reachableGenInv cfg reach) before after same)

/-- No sequence of replays or relays shortens a Hold. Whatever steps follow a registration,
the Hot candidate of that generation is eligible only a full Hold after the monotonic time
it was reserved at. -/
theorem holdNeverShortened (cfg : Config) {s : NodeState} (reach : Reachable cfg s)
    (steps : List (StepEnv × Action)) (c c' : Candidate) (before : c ∈ s.candidates)
    (after : c' ∈ (stepsFrom cfg s steps).candidates) (same : c.gen = c'.gen)
    (u : NodeState) (env : StepEnv) (hot : c'.role = .hot) (eligible : c'.eligible cfg u env = true) :
    c.reservedAt ≤ env.nowMono ∧ cfg.policy.hold ≤ env.nowMono - c.reservedAt := by
  obtain ⟨_, _, reserved, _⟩ := Candidate.stampSchedule
    ((stepsTighten cfg s steps).resident (reachableGenInv cfg reach) before after same)
  rw [← reserved]
  exact eligibleHotMature cfg u env c' hot eligible

end S25
