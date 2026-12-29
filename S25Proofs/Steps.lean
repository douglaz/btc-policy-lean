prelude
import S25Proofs.LedgerBound

namespace S25

theorem checkedMemberClass (cfg : Config) (expiry : Nat) (role : Role) (m : RawMember)
    (coins : List Coin) (unconfirmed : List Outpoint) (c : CheckedTx)
    (ok : checkedMember cfg expiry role m coins unconfirmed = .ok c) :
    cfg.policy.classify c.tx = some c.txClass ∧ c.txClass = role := by
  unfold checkedMember at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ifErrorOk,
    Bool.not_eq_true] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, classified, _, _, _, eq⟩ := ok
  cases eq
  exact ⟨(by simpa using classified : _ ∧ _).1, rfl⟩

theorem checkedMemberUserSigOk (cfg : Config) (expiry : Nat) (role : Role) (m : RawMember)
    (coins : List Coin) (unconfirmed : List Outpoint) (c : CheckedTx)
    (ok : checkedMember cfg expiry role m coins unconfirmed = .ok c) : c.userSigOk cfg = true := by
  unfold checkedMember at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ifErrorOk,
    Bool.not_eq_true] at ok
  obtain ⟨_, _, sigs, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := ok
  cases eq
  have both : m.userSigOk cfg = true := by simpa using sigs
  rw [RawMember.userSigOk, Bool.and_eq_true] at both
  exact both.2

theorem startAlternateCandidates (cfg : Config) (s : NodeState) (receipt : CarrierReceipt)
    (key : CarrierKey) (owner : SpendToken) (req : SpendRequest) (outer : Bool) :
    (s.startAlternate cfg receipt key owner req outer).state.candidates = s.candidates := by
  unfold NodeState.startAlternate
  simp only [Id.run, idPure]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem finishOuterReceiptCandidates (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (v : CarrierLookup) :
    (s.finishCarrierReceipt cfg env receipt true v).state.candidates = s.candidates := by
  cases v <;> rfl

theorem outerReceiptCandidates (cfg : Config) (s : NodeState) (env : StepEnv)
    (peer : NodeId) (req : SpendRequest) (token : SpendToken) :
    (s.resolveCarrier cfg env peer req token true).state.candidates = s.candidates := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · exact startAlternateCandidates cfg s _ _ _ _ _
  · exact finishOuterReceiptCandidates cfg s _ _ _

theorem completeOuterReceiptCandidates (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) (outer : claim.outerStale = true) :
    (s.completeAlternate cfg env claim unwind).state.candidates = s.candidates := by
  unfold NodeState.completeAlternate
  simp only [Id.run, idPure, outer]
  repeat' split
  all_goals first | rfl | exact finishOuterReceiptCandidates cfg _ _ _ _

theorem wrongAlternateClaimKeepsState (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) (work : AlternateWork)
    (active : s.alternateWork = some work) (different : (work.claim != claim) = true) :
    (s.completeAlternate cfg env claim unwind).state = s := by
  simp only [NodeState.completeAlternate, Id.run, active, different, ite_true]
  rfl

theorem pruneKeepsLiveCarrier (cfg : Config) (s : NodeState) (env : StepEnv) (i : HolderIntent)
    (resident : i ∈ s.intents) (before : env.nowMono < i.deadlineMono) :
    i ∈ (s.prune cfg env).intents := by
  apply List.mem_map.mpr
  refine ⟨i, resident, ?_⟩
  simp [show ¬env.nowMono ≥ i.deadlineMono from Nat.not_le.mpr before]

@[simp] theorem relayState (cfg : Config) (s : NodeState) (r : Request) (reply : Reply) :
    (s.relay cfg r reply).state = s := rfl

@[simp] theorem refuseState (s : NodeState) (reason : Refusal) (escape : Bool) :
    (Transition.refuse s reason escape : Transition α).state = s := rfl

@[simp] theorem pruneCandidates (cfg : Config) (s : NodeState) (env : StepEnv) :
    ∀ c ∈ (s.prune cfg env).candidates, c ∈ s.candidates := by
  intro c mem
  simp only [NodeState.prune, NodeState.refund, List.mem_filter] at mem
  exact mem.1

theorem holderDecisionCandidates (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent)
    (c' : Candidate) (mem : c' ∈ (s.holderDecision cfg now i).candidates) :
    ∃ c ∈ s.candidates, c' = c ∨ (c' = { c with opened := true } ∧ i.localAccepted = true ∧
      i.boundPair.any (fun pair => pair.1 == c.id || pair.2 == c.id) = true) := by
  simp only [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows] at mem
  split at mem
  · rename_i hot escape bound
    split at mem
    · rename_i accepted
      obtain ⟨c, cMem, made⟩ := List.mem_map.mp mem
      refine ⟨c, cMem, ?_⟩
      split at made
      · rename_i ids
        refine .inr ⟨made.symm, ?_, ?_⟩
        · simp only [Bool.and_eq_true] at accepted
          exact accepted.1
        · simp only [bound, Option.any_some, Bool.or_eq_true, beq_iff_eq]
          simp only [Bool.or_eq_true, beq_iff_eq] at ids
          exact ids.imp Eq.symm Eq.symm
      · exact .inl made.symm
    · exact ⟨c', mem, .inl rfl⟩
  · exact ⟨c', mem, .inl rfl⟩

theorem matchingHead (s : NodeState) (i : HolderIntent) : i ∈ s.matchingIntents i := by
  unfold NodeState.matchingIntents
  split <;> simp

end S25
