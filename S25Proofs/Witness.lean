prelude
import S25Proofs.Steps

namespace S25

def VerifiedHistory (cfg : Config) (s : NodeState) : Prop :=
  ∀ c ∈ s.retainedHistory.accepted, c.userSigOk cfg = true

theorem retainFoldVerified (cfg : Config) (members old : List CheckedTx)
    (verified : ∀ c ∈ members, c.userSigOk cfg = true)
    (prior : ∀ c ∈ old, c.userSigOk cfg = true) :
    ∀ c ∈ members.foldl (fun acc m => if acc.contains m then acc else m :: acc) old,
      c.userSigOk cfg = true := by
  induction members generalizing old with
  | nil => exact prior
  | cons h tail ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun c mem => verified c (List.mem_cons_of_mem h mem))
    split
    · exact prior
    · intro c mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact verified _ (List.mem_cons_self ..)
      · exact prior c mem

theorem publishSpendHistory (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stage propagate : Bool) :
    (s.publishSpend cfg req i reply stage propagate).state.retainedHistory.accepted =
      s.retainedHistory.accepted := by
  cases propagate <;> rfl

theorem reserveSlotAccepted (s : NodeState) (hot escape : Digest) :
    (s.reserveSlot hot escape).retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.reserveSlot
  split <;> rfl

theorem registerSpendVerified (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation) (prior : VerifiedHistory cfg s)
    (hs : hot.userSigOk cfg = true) (es : escape.userSigOk cfg = true) :
    VerifiedHistory cfg (s.registerSpend cfg env req i hot escape charges).state := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals
    simp only [VerifiedHistory, idPure, idBind, publishSpendHistory, reserveSlotAccepted,
      NodeState.acceptanceSchedule, NodeState.refreshWindows, NodeState.addReplay] at prior ⊢
    try exact prior
  all_goals first
    | (split <;> exact prior)
    | skip
  exact retainFoldVerified cfg [hot, escape] s.retainedHistory.accepted
    (by intro c mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> assumption) prior

theorem freshSpendVerified (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.freshSpend cfg env req i).state := by
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals
    simp only [idPure, idBind]
    first
      | (have h : VerifiedHistory cfg _ := prior
         simpa only [VerifiedHistory, publishSpendHistory, NodeState.addReplay, reserveSlotAccepted] using h)
      | exact prior
      | (apply registerSpendVerified
         · first
             | exact prior
             | (unfold VerifiedHistory NodeState.evaluated; split <;> exact prior)
         · exact checkedMemberUserSigOk cfg req.auth.expiry .hot req.hot _ _ _ ‹_›
         · exact checkedMemberUserSigOk cfg req.auth.expiry .escape req.escape _ _ _ ‹_›)
      | (unfold VerifiedHistory
         try simp only [publishSpendHistory, NodeState.addReplay, reserveSlotAccepted]
         first | exact prior | (unfold NodeState.evaluated; split <;> exact prior))

theorem ruleSpendVerified (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (pin : PinVerdict) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.ruleSpend cfg env req i pin).state := by
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals
    simp only [idPure, idBind]
    first
      | (unfold VerifiedHistory; simp only [publishSpendHistory, NodeState.acceptanceSchedule,
          NodeState.refreshWindows]; exact prior)
      | exact freshSpendVerified cfg s _ _ _ prior

theorem admitNonceHistory (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request)
    (t : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env r = .ok (t, n)) :
    t.retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.admitNonce at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

theorem ingressSpendVerified (cfg : Config) (s : NodeState) (env : StepEnv)
    (token : SpendToken) (req : SpendRequest) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.ingressSpend cfg env token req).state := by
  unfold NodeState.ingressSpend NodeState.spendOwner NodeState.spendOwnerWith
  split
  · exact prior
  · split
    · exact prior
    · rename_i t n ok
      have prev : VerifiedHistory cfg t := by
        unfold VerifiedHistory
        rw [admitNonceHistory cfg s env _ t n ok]
        exact prior
      simp only [Id.run, idPure, idBind]
      split
      · exact prev
      · split
        · exact prev
        · split
          · exact prev
          · exact ruleSpendVerified cfg t env req _ _ prev

theorem evaluatedAccepted (s : NodeState) (key : ReplayKey) :
    (s.evaluated key).retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.evaluated
  split <;> rfl

theorem registerRefreshVerified (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest)
    (prior : VerifiedHistory cfg s) : VerifiedHistory cfg (s.registerRefresh cfg env req).state := by
  unfold NodeState.registerRefresh
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals first
    | exact prior
    | (unfold VerifiedHistory NodeState.evaluated; split <;> exact prior)
    | skip
  all_goals
    have verified (c : CheckedTx) (h : checkedMember cfg req.auth.expiry .refresh req.refresh
        env.preflight.prevouts [] = .ok c) := checkedMemberUserSigOk cfg _ _ _ _ _ c h
    have verified := verified _ ‹_›
    simpa only [VerifiedHistory, relayState, NodeState.addReplay, NodeState.retainMembers, evaluatedAccepted]
      using retainFoldVerified cfg [_] s.retainedHistory.accepted
      (by intro c mem; simp only [List.mem_singleton] at mem; subst c; exact verified) prior

theorem ingressRefreshVerified (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest)
    (prior : VerifiedHistory cfg s) : VerifiedHistory cfg (s.ingressRefresh cfg env req).state := by
  unfold NodeState.ingressRefresh
  split
  · exact prior
  · rename_i t n ok
    have prev : VerifiedHistory cfg t := by
      unfold VerifiedHistory
      rw [admitNonceHistory cfg s env _ t n ok]
      exact prior
    simp only [Id.run]
    repeat' split
    all_goals first | exact prev | exact registerRefreshVerified cfg _ _ _ prev

theorem confirmCarrierHistory (cfg : Config) (s : NodeState) (env : StepEnv) (r : CarrierReceipt)
    (key : CarrierKey) :
    (s.confirmCarrier cfg env r key).state.retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i t counted
      simp only [NodeState.countHolder, bind, Option.bind] at counted
      split at counted
      · contradiction
      · simp only at counted
        repeat' split at counted
        all_goals first | contradiction | (cases counted; rfl)

theorem finishCarrierReceiptHistory (cfg : Config) (s : NodeState) (env : StepEnv) (r : CarrierReceipt)
    (outer : Bool) (v : CarrierLookup) :
    (s.finishCarrierReceipt cfg env r outer v).state.retainedHistory.accepted = s.retainedHistory.accepted := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | rfl | (split <;> first | rfl | exact confirmCarrierHistory cfg _ _ _ _)

theorem resolveCarrierHistory (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (outer : Bool) :
    (s.resolveCarrier cfg env peer req token outer).state.retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · unfold NodeState.startAlternate
    simp only [Id.run, idPure, idBind]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  · exact finishCarrierReceiptHistory cfg _ _ _ _ _

theorem receiveRelayVerified (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : Request) (token : SpendToken) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.receiveRelay cfg env peer req token).state := by
  cases req with
  | refresh r => exact ingressRefreshVerified cfg s env r prior
  | spend r =>
    have acquired : VerifiedHistory cfg (s.acquire cfg token).state := by
      unfold NodeState.acquire
      dsimp only
      split
      · exact prior
      · split <;> exact prior
    unfold NodeState.receiveRelay NodeState.relaySpend
    simp only [Id.run]
    repeat' split
    all_goals simp only [VerifiedHistory, idPure, idBind, Transition.withoutEffects, resolveCarrierHistory]
    all_goals first
      | exact prior
      | exact acquired
      | (split <;> try split <;> exact prior)
      | exact ingressSpendVerified cfg s env token r prior
      | exact ingressSpendVerified cfg _ env token r acquired

theorem beginRulingVerified (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.beginRuling cfg env token req).state := by
  unfold NodeState.beginRuling
  simp only [Id.run]
  split
  · exact prior
  · split
    · exact prior
    · rename_i t n ok
      have prev : VerifiedHistory cfg t := by
        unfold VerifiedHistory
        rw [admitNonceHistory cfg s env _ t n ok]
        exact prior
      simp only [idPure, idBind]
      split
      · exact prev
      · split
        · exact prev
        · split <;> exact prev

theorem endRulingVerified (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) (unwind : Bool) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.endRuling cfg env token req unwind).state := by
  unfold NodeState.endRuling NodeState.endRulingWith
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals first | exact prior | exact ruleSpendVerified cfg _ _ _ _ _ prior

theorem completeAlternateVerified (cfg : Config) (s : NodeState) (env : StepEnv) (claim : AlternateClaim)
    (unwind : Bool) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.completeAlternate cfg env claim unwind).state := by
  unfold NodeState.completeAlternate
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals first
    | exact prior
    | (unfold VerifiedHistory; rw [finishCarrierReceiptHistory]; exact prior)


theorem VerifiedHistory.ofEqual {cfg : Config} {s t : NodeState}
    (prior : VerifiedHistory cfg s) (same : t.retainedHistory.accepted = s.retainedHistory.accepted) :
    VerifiedHistory cfg t := by
  unfold VerifiedHistory
  rw [same]
  exact prior

theorem recordStaleHistory (cfg : Config) (s : NodeState) (peer water : Nat) (skew : Int) :
    (s.recordStale cfg peer water skew).retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.recordStale NodeState.recordStaleWith
  dsimp only
  split
  · unfold NodeState.appendAlertWith
    dsimp only
    split <;> rfl
  · split <;> rfl

theorem checkChannelAcceptedHistory (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (next : NodeState) (ok : s.checkChannel cfg env h = .ok next) :
    next.retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

theorem checkChannelDeniedHistory (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (t : Transition Empty) (failed : s.checkChannel cfg env h = .error t) :
    t.state.retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at failed
  dsimp only at failed
  repeat' (split at failed <;> try contradiction)
  all_goals cases failed
  all_goals first | rfl | exact recordStaleHistory cfg _ _ _ _

theorem staleRelayVerified (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (req : Request) (token : SpendToken) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.staleRelay cfg env h req token).state := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · unfold VerifiedHistory
      rw [resolveCarrierHistory]
      exact prior
    · exact prior
  · exact prior

macro "unchanged_history" : tactic => `(tactic| (
  try simp only [Id.run, idPure, idBind, NodeState.markExposed, NodeState.updateCandidate,
    NodeState.evict, NodeState.refund, NodeState.appendAlert, NodeState.appendAlertWith]
  repeat' (split <;> try simp only [idPure, idBind, NodeState.markExposed,
    NodeState.updateCandidate, NodeState.evict, NodeState.refund, NodeState.appendAlert, NodeState.appendAlertWith])
  all_goals assumption))

theorem storedPartialKeepsHistory (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (msg : PartialMessage) (prior : VerifiedHistory cfg s) :
    VerifiedHistory cfg (s.storePartial cfg env peer msg).state := by
  unfold NodeState.storePartial
  unchanged_history

theorem runVerifiedHistory (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (prior : VerifiedHistory cfg s) : VerifiedHistory cfg (Node.run cfg s env action).state := by
  have retired : VerifiedHistory cfg (s.retirementPass env.preflight) := by
    unfold VerifiedHistory
    rw [retirementKeepsAccepted]
    exact prior
  cases action <;> simp only [Node.run, Node.runRelay, Transition.mapEffects, Transition.withoutEffects]
  case acquireSpendToken t => unfold NodeState.acquire; unchanged_history
  case ingressSpend t req =>
    split
    · exact prior
    · exact ingressSpendVerified cfg s env t req prior
  case ingressRefresh req => exact ingressRefreshVerified cfg s env req prior
  case rulingSpend t req phase =>
    cases phase
    · exact beginRulingVerified cfg s env t req prior
    · exact endRulingVerified cfg s env t req false prior
    · exact endRulingVerified cfg s env t req true prior
  case completeAlternate claim unwind => exact completeAlternateVerified cfg s env claim unwind prior
  case receiveRelay h req t =>
    split
    · rename_i next ok
      exact receiveRelayVerified cfg next env h.peer req t
        (prior.ofEqual (checkChannelAcceptedHistory cfg s env h next ok))
    · rename_i denied failed
      have prev := prior.ofEqual (checkChannelDeniedHistory cfg s env h denied failed)
      split
      · exact staleRelayVerified cfg denied.state env h req t prev
      · exact prev
  case authorizePartial id mode => unfold NodeState.authorize NodeState.commitPartialAuthority; unchanged_history
  case dispatchPartial id => unfold NodeState.dispatch; unchanged_history
  case dispatchRelay nonce => unfold NodeState.dispatchRelay; unchanged_history
  case receivePartial h msg =>
    split
    · rename_i next ok
      exact storedPartialKeepsHistory cfg next env h.peer msg
        (prior.ofEqual (checkChannelAcceptedHistory cfg s env h next ok))
    · rename_i denied failed
      exact prior.ofEqual (checkChannelDeniedHistory cfg s env h denied failed)
  case proposeAssemble id => unfold NodeState.propose; unchanged_history
  case handoffEffect id => unfold NodeState.handoff; unchanged_history
  case observeSettlement tx => unfold NodeState.settle; unchanged_history
  case prunePass => exact retired
  case recordAlert tx point script => unfold NodeState.recordWatch; unchanged_history
  all_goals exact prior

theorem retainFailedRelayHistory (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).retainedHistory.accepted = s.retainedHistory.accepted := by
  unfold NodeState.retainFailedRelay
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem commitLatchesHistory (s next : NodeState) (env : StepEnv) (action : Action) :
    (Node.commitLatches s next env action).retainedHistory.accepted = next.retainedHistory.accepted := rfl

theorem stepVerifiedHistory (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (prior : VerifiedHistory cfg s) : VerifiedHistory cfg (Node.step cfg s env action).state := by
  unfold Node.step Node.stepWith
  simp only [VerifiedHistory, commitLatchesHistory, retainFailedRelayHistory]
  have commit : ∀ t : Transition Effect, VerifiedHistory cfg t.state →
      VerifiedHistory cfg (Node.commitLedger cfg s t).state := by
    intro t verified
    unfold Node.commitLedger
    split
    · exact verified
    · exact prior
  apply commit
  split
  · split <;> exact prior
  · exact runVerifiedHistory cfg s _ action prior

theorem reachableVerifiedHistory (cfg : Config) {s : NodeState} (reach : Reachable cfg s) :
    VerifiedHistory cfg s := by
  induction reach with
  | initial => intro _ mem; contradiction
  | step _ env action ih => exact stepVerifiedHistory cfg _ env action ih

theorem law6 (cfg : Config) : Law6 cfg := by
  intro entry reach e emitted tx authority
  obtain ⟨c, _, eq, _, prior, witnesses⟩ :=
    stepAuthorityHasOrigin cfg entry.before entry.env entry.action e tx emitted authority
  have accepted : tx ∈ entry.before.retainedHistory.accepted := eq ▸ prior
  refine ⟨accepted, reachableVerifiedHistory cfg reach tx accepted, ?_⟩
  cases e with
  | handoff kind sent result => exact witnesses.1
  | relay | authority | wirePartial => trivial

end S25
