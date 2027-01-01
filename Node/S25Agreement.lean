import Node.S25.Http
import Node.S25.Ingress
import Node.S25.Assembly
import S25Proofs.Authority
import S25Proofs.LedgerBound
import S25Proofs.Steps
import S25Proofs.Calls

namespace Node.S25Agreement

open S25

theorem startup_valid (input : ByteArray) (crypto : Crypto) (pinSlots : Configuration.PinSlots)
    (cfg : S25.Config) (loaded : S25Config.parse input crypto pinSlots = .ok cfg) :
    (∃ localConfig sealed, Configuration.parseRevisionFive input pinSlots = .ok (localConfig, sealed) ∧
      S25Config.fromValidated localConfig sealed crypto = .ok cfg) ∧
    cfg.policy.valid = true ∧ cfg.member ∈ cfg.policy.members ∧
      Reachable cfg (S25Config.initial cfg) ∧
      (S25Config.initial cfg).ledger.limit = cfg.policy.hotMaxWindow ∧
      (S25Config.initial cfg).inFlightTokens = [] ∧
      (S25Config.initial cfg).lastDeadlineTick = none := by
  refine ⟨?_, cfg.valid, cfg.membership, .initial, rfl, rfl, rfl⟩
  cases parsed : Configuration.parseRevisionFive input pinSlots with
  | error error => simp [S25Config.parse, parsed, bind, Except.bind] at loaded
  | ok startup =>
    obtain ⟨localConfig, sealed⟩ := startup
    exact ⟨localConfig, sealed, rfl, by simpa [S25Config.parse, parsed, bind, Except.bind] using loaded⟩

theorem lock_order_acyclic (a b : LockRank) (entry : LockRank.canEnter (some a) b = true) :
    a = .sign ∧ b = .store ∧ LockRank.canEnter (some b) a = false := by
  obtain ⟨rfl, rfl⟩ := Locks.lock_order_acyclic a b entry
  exact ⟨rfl, rfl, rfl⟩

theorem permit_limits (cfg : S25.Config) :
    S25State.permitLimit cfg .sign = 2 ∧
    S25State.permitLimit cfg .channel = cfg.limits.channelPermits :=
  ⟨rfl, rfl⟩

theorem free_permit_agrees (cfg : S25.Config) (owners : List SpendToken) (surface : Surface) (permit : Nat)
    (found : S25State.freePermit cfg owners surface = some permit) :
    permit < surface.permitLimit cfg.limits.channelPermits ∧
      (owners.any (fun owner => owner.surface == surface && owner.permit == permit)) = false := by
  unfold S25State.freePermit at found
  have bound := List.mem_range.mp (List.mem_of_find?_eq_some found)
  have fresh := List.find?_some found
  exact ⟨Nat.lt_of_lt_of_le bound (Nat.min_le_left ..), by simpa using fresh⟩

theorem detached_token_admissible (cfg : S25.Config) (s : NodeState) (token : SpendToken)
    (ledger : s.ledger.limit = cfg.policy.hotMaxWindow)
    (live : s.refusesSigning = false)
    (found : S25State.freePermit cfg s.inFlightTokens token.surface = some token.permit) :
    (S25State.acquireSpendStep cfg s token).state.inFlightTokens = token :: s.inFlightTokens := by
  obtain ⟨bound, fresh⟩ := free_permit_agrees cfg _ _ _ found
  simp [S25State.acquireSpendStep, S25.Node.step, S25.Node.stepWith, S25.Node.run, Action.channel, Action.linkRefused, Action.publicIngress,
    S25.Node.commitLedger, S25Clock.noInput,
    StepEnv.effective, NodeState.retainFailedRelay, NodeState.acquire, Transition.withoutEffects,
    live, Nat.not_le.mpr bound, fresh, ledger]
  rfl

theorem detached_token_release (cfg : S25.Config) (s : NodeState) (token : SpendToken)
    (ledger : s.ledger.limit = cfg.policy.hotMaxWindow)
    (noRuling : (s.nonceLog.any (fun entry => entry.owner == some token)) = false) :
    (S25State.releaseSpendStep cfg s token).state.inFlightTokens =
      s.inFlightTokens.filter (· != token) := by
  simp [S25State.releaseSpendStep, S25.Node.step, S25.Node.stepWith, S25.Node.run, Action.channel, Action.linkRefused, Action.publicIngress, S25.Node.commitLedger,
    NodeState.releaseToken, NodeState.retainFailedRelay, ledger, noRuling]
  rfl

theorem typed_clocks (cfg : S25.Config) (s : NodeState) (raw : S25Clock.RawWall)
    (mono : S25Clock.Monotonic) (env : StepEnv) (action : Action) :
    let sample := S25Clock.environment s raw mono env
    sample.sample = ⟨raw.seconds.toNat, max s.coordHighWater raw.seconds.toNat,
      mono.seconds, s.chanHighWater⟩ ∧ (S25.Node.step cfg s sample action).obs.clocks = sample.sample := by
  simp [S25Clock.environment, S25Clock.nowEff, S25.Node.step, S25.Node.stepWith, StepEnv.effective, StepEnv.sample]

theorem monotonic_hot_clock (clock : S25Clock.HotClock) (a b : Nat) (ordered : a ≤ b) :
    (S25Clock.nowMono clock a).seconds ≤ (S25Clock.nowMono clock b).seconds :=
  Nat.div_le_div_right (Nat.sub_le_sub_right ordered _)

theorem deadline_agrees (cfg : S25.Config) (s : NodeState) (view : Poison.Snapshot)
    (raw : S25Clock.RawWall) (env : StepEnv)
    (ledger : s.ledger.limit = cfg.policy.hotMaxWindow) :
    let input := S25Clock.environment s raw ⟨env.nowMono⟩ env
    let next := view.deadline (S25State.deadlineDue s raw) raw.seconds
    next.applyTo s = (S25.Node.step cfg (view.applyTo s) input .deadlineTick).state := by
  simp [S25Clock.environment, S25Clock.nowEff, S25State.deadlineDue, Poison.Snapshot.deadline,
    Poison.Snapshot.applyTo, S25.Node.step, S25.Node.stepWith, S25.Node.run, Action.channel, Action.linkRefused, Action.publicIngress,
    S25.Node.commitLedger, NodeState.retainFailedRelay, StepEnv.effective, NodeState.deadlineTick, ledger]
  unfold S25.Node.commitLatches
  simp [Action.finishedChannelTokens, NodeState.cutoff]
  rfl

theorem poison_agrees (cfg : S25.Config) (s : NodeState) (view : Poison.Snapshot) (env : StepEnv)
    (ledger : s.ledger.limit = cfg.policy.hotMaxWindow) :
    view.close.applyTo s = (S25.Node.step cfg (view.applyTo s) env .poisonLatch).state := by
  simp [Poison.Snapshot.close, Poison.Snapshot.applyTo, S25.Node.step, S25.Node.stepWith, S25.Node.run, Action.channel, Action.linkRefused,
    Action.publicIngress, S25.Node.commitLedger, NodeState.retainFailedRelay, ledger]
  unfold S25.Node.commitLatches
  simp [Action.finishedChannelTokens]

theorem prune_agrees (cfg : S25.Config) (s : NodeState) (env : StepEnv) :
    S25State.pruneStep cfg s env = S25.Node.step cfg s env .prunePass :=
  rfl

theorem record_alert_agrees (cfg : S25.Config) (s : NodeState) (env : StepEnv)
    (observed : VerifiedTx) (point : Outpoint) (script : Bytes) :
    S25State.alertStep cfg s env observed point script =
      S25.Node.step cfg s env (.recordAlert observed point script) :=
  rfl

inductive DeadlineWrite where
  | publish | persist

theorem volatile_before_persistence (publication : Poison.Publication) :
    let publish : StateM (List DeadlineWrite) Poison.Publication := do
      modify (· ++ [.publish])
      return publication
    let persist := fun (done : Poison.Publication) =>
      if done.persistRequired then modify (· ++ [DeadlineWrite.persist]) else pure ()
    ((S25State.publishThenPersist publish persist).run []).2 =
      if publication.persistRequired then [.publish, .persist] else [.publish] := by
  cases h : publication.persistRequired <;> simp [S25State.publishThenPersist, h] <;> rfl

theorem persistence_requires_publication (published : Poison.Publication)
    (persist : published.persistRequired = true) :
    published.before.locked = false ∧ published.after.locked = true := by
  simpa [Poison.Publication.persistRequired] using persist

theorem poisoned_heartbeat_frozen (view : Poison.Snapshot) (due : Bool) (raw : UInt64)
    (poison : view.poisoned = true) :
    (view.deadline due raw).heartbeat = view.heartbeat := by
  simp [Poison.Snapshot.deadline, NodeState.deadlineTick, Poison.Snapshot.applyTo, poison]

/-- API-19: the heartbeat a published deadline tick carries is the core tick's, and off
    poison that is the ten-second bucket of the raw wall clock, never below the one before. -/
theorem heartbeat_is_core_tick (view : Poison.Snapshot) (due : Bool) (raw : UInt64) :
    (view.deadline due raw).heartbeat =
        ((view.applyTo {}).deadlineTick
          { rawWall := raw.toNat, nowEff := 0, nowMono := 0, chanHighWater := 0 }).lastDeadlineTick ∧
      (view.poisoned = false →
        (view.deadline due raw).heartbeat = some (max (view.heartbeat.getD 0) (raw.toNat / 10 * 10))) := by
  refine ⟨rfl, fun live => ?_⟩
  simp [Poison.Snapshot.deadline, NodeState.deadlineTick, Poison.Snapshot.applyTo, live]

theorem poisoned_egress_halted (cfg : S25.Config) (s : NodeState) (view : Poison.Snapshot)
    (env : StepEnv) (action : Action) :
    (S25.Node.step cfg (view.close.applyTo s) env action).effects = [] :=
  poisonQuiet cfg _ env action rfl

theorem health_agrees (cfg : S25.Config) (s : NodeState) (view : Poison.Snapshot) (serving claimed : Bool)
    (ledger : s.ledger.limit = cfg.policy.hotMaxWindow) :
    let input := { S25Clock.noInput with
      serving := serving, generationClaimed := claimed, vaultWalletServing := view.walletServing }
    (S25Http.healthObs cfg view serving claimed).body =
      (S25.Node.step cfg (view.applyTo s) input .health).obs.body := by
  simp [S25Http.healthObs, S25Config.initial, S25.Node.initial, HotLedger.empty,
    Poison.Snapshot.applyTo, S25.Node.step, S25.Node.stepWith, S25.Node.run, Action.channel, Action.linkRefused, Action.publicIngress,
    S25.Node.commitLedger, NodeState.retainFailedRelay, ledger, S25Clock.noInput]
  rfl

theorem pending_agrees (cfg : S25.Config) (s : NodeState) (env : StepEnv) :
    S25Http.pendingObs cfg s env = (S25.Node.step cfg s env .pending).obs :=
  rfl

theorem events_agree (cfg : S25.Config) (s : NodeState) (since : Nat) :
    S25Http.eventsObs cfg s since = (S25.Node.step cfg s S25Clock.noInput (.events since)).obs :=
  rfl

theorem admitted_spend_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (request : SpendRequest) (token : SpendToken) :
    S25Ingress.beginSpend cfg token request state env =
      S25.Node.step cfg state env (.rulingSpend token request .begin) := rfl

theorem ruling_finish_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (request : SpendRequest) (token : SpendToken) :
    S25Ingress.rulingStep cfg token request .finish state env =
      S25.Node.step cfg state env (.rulingSpend token request .finish) := rfl

theorem refresh_admission_refusal_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (request : RefreshRequest) (token : SpendToken) (reason : S25.Refusal)
    (denied : state.admitNonce cfg (env.effective state) (.refresh request) = .error reason) :
    S25Ingress.beginRefresh cfg token request state env =
      S25.Node.step cfg state env (.ingressRefresh request) := by
  simp [S25Ingress.beginRefresh, S25.Node.stepBeginRefresh, S25.Node.step, S25.Node.stepWith,
    S25.Node.run, NodeState.beginRefresh, NodeState.ingressRefresh, denied]

theorem refresh_registration_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (request : RefreshRequest) (token : SpendToken) (subordinated : Bool) :
    S25Ingress.finishRefresh cfg token request subordinated false state env =
      S25.Node.stepEndRefresh cfg state env request token subordinated false := rfl

theorem refresh_admission_subordination (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (request : RefreshRequest)
    (time : expiryGate cfg (env.registrationSample state) request.auth.expiry = none)
    (decoded : request.refresh.hasNonWitnessUtxo = false) :
    (state.finishRefresh cfg env request true).reply = .refused .refreshSubordinated := by
  simp [NodeState.finishRefresh, time, decoded, NodeState.relay]

theorem spend_decode_precedes_replay (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (request : SpendRequest) (intent : HolderIntent) (pin : PinVerdict)
    (clock : env.commitGate cfg state request.auth.expiry = none)
    (registration : spendClockGate cfg (env.registrationSample state) request.auth.expiry = none)
    (budget : env.pinBudgetOk = true) (valid : (pin == .invalid) = false)
    (decodeFailed : (request.hot.hasNonWitnessUtxo || request.escape.hasNonWitnessUtxo) = true) :
    (state.ruleSpend cfg env request intent pin).reply = .refused .malformed := by
  simp [NodeState.ruleSpend, NodeState.publishSpend, clock, registration, budget, valid, decodeFailed]

theorem carrier_fresh_continuation (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (header : ChannelHeader) (request : Request) (token : SpendToken) :
    S25Ingress.resumeRelay cfg token header .fresh request state env =
      S25.Node.stepWith cfg state env (.receiveRelay header request token)
        (fun clocks => S25.Node.runRelay cfg clocks header request token (.ok state)) := rfl

theorem carrier_stale_continuation (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (header : ChannelHeader) (request : Request) (token : SpendToken) :
    S25Ingress.resumeRelay cfg token header .stale request state env =
      S25.Node.stepWith cfg state env (.receiveRelay header request token)
        (fun clocks => (state.staleRelay cfg clocks header request token).withoutEffects) := rfl

theorem admitted_relay_uses_core_holder_transition (cfg : S25.Config) (state next : NodeState) (env : StepEnv)
    (header : ChannelHeader) (request : Request) (token : SpendToken)
    (admitted : state.checkChannel cfg env header = .ok next) :
    S25.Node.run cfg state env (.receiveRelay header request token) =
      S25.Node.runRelay cfg env header request token (.ok next) := by
  simp only [S25.Node.run, admitted]

theorem alternate_owner_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) :
    S25Ingress.alternateStep cfg claim unwind state env =
      S25.Node.step cfg state env (.completeAlternate claim unwind) := rfl

theorem bind_ruling_requires_owner (cfg : S25.Config) (state : NodeState) (token : SpendToken) (request : SpendRequest)
    (tag carrier : Digest) (pin : PinVerdict) (unowned : state.rulingOwned token request = false) :
    state.bindRuling cfg token request tag carrier pin = state := by
  simp [NodeState.bindRuling, unowned]

theorem decoded_refusal_http_status (cfg : S25.Config) (surface : Surface) (obs : PublicObs)
    (refusal : SignRefusal) (decoded : obs.body = .reply (.refused refusal)) :
    (S25Reply.encode cfg.policy surface obs).status = obs.status := by
  simp [S25Reply.encode, decoded, Routes.Reply.json]

theorem auth_detail_preserves_earlier_refusal (auth : S25Ingress.Authentication) (obs : PublicObs)
    (refusal : SignRefusal) (decoded : obs.body = .reply (.refused refusal))
    (different : (refusal.code == .COORD_AUTH_INVALID && refusal.check == "coord_sig") = false) :
    S25Ingress.authDetail auth obs = obs := by
  cases detail : auth.detail <;>
    simp only [S25Ingress.authDetail, decoded, detail, different, Bool.false_eq_true, ite_false]

theorem channel_poison_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (header : ChannelHeader) (request : Request) (token : SpendToken) (poisoned : state.poisoned = true)
    (pinned : cfg.policy.pinsLink cfg.member.node env.link = true) :
    (S25Ingress.channelPoisonReply state.poisoned).map Routes.Reply.status =
      some (S25.Node.step cfg state { env with framing := .ready } (.receiveRelay header request token)).obs.status := by
  simp [S25Ingress.channelPoisonReply, Channel.failed, Routes.Reply.error, Routes.Reply.json, S25.Node.step,
    S25.Node.stepWith, Action.channel, Action.linkRefused, StepEnv.effective, poisoned, pinned]

theorem alternate_nonowner_keeps_claim (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (work : AlternateWork) (unwind : Bool) (active : state.alternateWork = some work)
    (different : (work.claim != claim) = true) :
    (S25Ingress.alternateStep cfg claim unwind state env).state.alternateWork = state.alternateWork := by
  rw [alternate_owner_agrees]
  have unchanged := wrongAlternateClaimKeepsState cfg state (env.effective state) claim unwind work active different
  by_cases ledger : state.ledger.limit = cfg.policy.hotMaxWindow <;>
    simp [S25.Node.step, S25.Node.stepWith, S25.Node.run, Action.channel, Action.linkRefused, Action.publicIngress,
      S25.Node.commitLedger, Transition.withoutEffects, unchanged, ledger, Transition.refuse,
      NodeState.retainFailedRelay] <;> rfl

theorem authorize_partial_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (member : Digest) (mode : PartialMode) :
    S25State.authorizeStep cfg member mode state env =
      S25.Node.step cfg state env (.authorizePartial member mode) := rfl

theorem authorized_partial_has_eligible_origin (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (member : Digest) (mode : PartialMode) (row : PartialRow)
    (emitted : Effect.authority row ∈ (S25State.authorizeStep cfg member mode state env).effects) :
    EligibleOrigin cfg state (env.effective state) (.authority row) row.member := by
  exact stepAuthorityHasOrigin cfg state env (.authorizePartial member mode) (.authority row) row.member
    emitted rfl

theorem partial_fence_uses_shared_write_fence (shared : S25State.Shared) (worker : Locks.Section)
    (entry : QueueEntry) :
    shared.partialWriteFence worker entry =
      shared.writeFence worker (S25State.partialWriteCheck shared.config entry) := rfl

/-- The partial write runs through a link of the same guard that `poisonLatch` publishes to
    and severs, so the transport handoff is ordered against lock-free poison. -/
theorem partial_post_uses_guard_link (shared : S25State.Shared) (endpoint : String) (body : ByteArray)
    (limit seconds : Nat) (fence : Http.WriteFence) :
    S25Partial.post shared endpoint body limit seconds fence =
      Http.postChannel endpoint body limit (min (seconds * 1000) (2^64 - 1))
        (fun status payload => pure (Sender.Reply.classify status payload)) fence (link := some shared.link) :=
  rfl

theorem poisoned_write_fence (view : Poison.Snapshot) (valid : Bool) (write : Option α)
    (poisoned : view.poisoned = true) :
    Locks.gatedWrite (m := Id) (pure view) valid (pure write) = none := by
  cases valid <;> simp [Locks.gatedWrite, poisoned, pure, bind, Id.run, idPure, idBind]

theorem dispatch_partial_retry_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (entry : QueueEntry) (ledger : state.ledger.limit = cfg.policy.hotMaxWindow)
    (healthy : state.poisoned = false) (intact : state.effectJournal.integrityFault = false)
    (queued : state.effectJournal.queue.find? (·.id == entry.id) = some entry)
    (recorded : state.effectJournal.rows.contains entry.row = true)
    (live : max state.coordHighWater env.rawWall ≤ entry.row.originalDeadline) :
    let input := { env with transport := .retry }
    let result := S25State.dispatchStep cfg entry.id state input
    S25State.partialWriteCheck cfg entry state env = (true, none) ∧
      result.effects = [.wirePartial entry.recipient entry.row.message .retry] ∧
      result.state.effectJournal.queue = state.effectJournal.queue ∧
      result.state.effectJournal.rows = state.effectJournal.rows := by
  simp [S25State.partialWriteCheck, S25State.dispatchStep, S25.Node.step, S25.Node.stepWith,
    Action.channel, Action.linkRefused, Action.publicIngress, StepEnv.effective, S25.Node.run, NodeState.dispatch,
    NodeState.recordPartialDispatch, Transition.mapEffects, S25.Node.commitLedger,
    NodeState.retainFailedRelay, healthy, intact, queued, recorded, Nat.not_lt.mpr live, ledger]
  unfold S25.Node.commitLatches
  exact ⟨rfl, rfl⟩

theorem dispatch_partial_expired_blocks_fence (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (entry : QueueEntry) (queued : state.effectJournal.queue.find? (·.id == entry.id) = some entry)
    (expired : entry.row.originalDeadline < max state.coordHighWater env.rawWall) :
    (S25State.partialWriteCheck cfg entry state env).1 = false := by
  have noEffects : (state.dispatch (({ env with transport := .retry } : StepEnv).effective state)
      entry.id).effects = [] := by
    unfold NodeState.dispatch
    simp only [Id.run, idPure, queued, StepEnv.effective, gt_iff_lt, expired,
      ite_true, Transition.refuse]
    split <;> rfl
  unfold S25State.partialWriteCheck S25State.dispatchStep S25.Node.step S25.Node.stepWith
  simp only [queued, ite_true, Action.channel, Action.linkRefused, Action.publicIngress, Bool.false_and, Bool.false_eq_true, ite_false,
    S25.Node.run, Transition.mapEffects, noEffects, List.map_nil]
  unfold S25.Node.commitLedger
  split <;> simp [Transition.refuse]

theorem admitted_partial_continuation_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (header : ChannelHeader) (msg : PartialMessage) :
    S25Partial.admittedStep cfg header msg state env =
      S25.Node.stepWith cfg state env (.receivePartial header msg)
        (fun clocks => (state.storePartial cfg clocks header.peer msg).withoutEffects) := rfl

theorem full_partial_step_uses_admitted_transition (cfg : S25.Config) (state admitted : NodeState)
    (env : StepEnv) (header : ChannelHeader) (msg : PartialMessage)
    (checked : state.checkChannel cfg (env.effective state) header = .ok admitted) :
    S25.Node.step cfg state env (.receivePartial header msg) =
      S25.Node.stepWith cfg state env (.receivePartial header msg)
        (fun clocks => (admitted.storePartial cfg clocks header.peer msg).withoutEffects) := by
  simp only [S25.Node.step, S25.Node.stepWith, S25.Node.run, checked]

theorem partial_header_fields_precede_lookup (cfg : S25.Config) (state : NodeState) (env : StepEnv)
    (peer : NodeId) (msg : PartialMessage) :
    (msg.wallet ≠ cfg.policy.wallet →
      (state.storePartial cfg env peer msg).reply = .refused .wallet) ∧
    (msg.wallet = cfg.policy.wallet → msg.signer ≠ peer →
      (state.storePartial cfg env peer msg).reply = .refused .signer) ∧
    (msg.wallet = cfg.policy.wallet → msg.signer = peer → msg.sighashAll = false →
      (state.storePartial cfg env peer msg).reply = .refused .sighash) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;>
    simp [NodeState.storePartial, Transition.refuse, *]

theorem admitted_partial_expiry_evicts_and_refunds (cfg : S25.Config) (state : NodeState)
    (env : StepEnv) (header : ChannelHeader) (msg : PartialMessage) (candidate : Candidate)
    (ready : env.framing = .ready) (healthy : state.poisoned = false)
    (pinned : cfg.policy.pinsLink cfg.member.node env.link = true)
    (ledger : state.ledger.limit = cfg.policy.hotMaxWindow)
    (wallet : msg.wallet = cfg.policy.wallet) (signer : msg.signer = header.peer) (sighash : msg.sighashAll)
    (resident : Candidate.find state msg.member = some candidate)
    (expired : candidate.checked.expiry < max state.coordHighWater env.rawWall)
    (noDelay : state.delayedKeep candidate (max state.coordHighWater env.rawWall) = false) :
    let result := S25Partial.admittedStep cfg header msg state env
    let evicted := state.evict candidate.id env.rawWall
    result.obs.status = 409 ∧ result.obs.body = .reply .unknownCandidate ∧
      result.state.candidates = evicted.candidates ∧ result.state.ledger = evicted.ledger ∧
      result.state.effectJournal = state.effectJournal ∧ result.effects = [] := by
  simp [S25Partial.admittedStep, S25.Node.stepAdmittedPartial, S25.Node.stepWith, Action.channel, Action.linkRefused,
    Action.publicIngress, S25.Node.commitLedger, StepEnv.effective,
    NodeState.storePartial, Transition.withoutEffects, Transition.refuse, Refusal.channelView,
    Reply.publicView, PublicReply.status, S25.Node.projectedBody, NodeState.retainFailedRelay,
    NodeState.evict, NodeState.refund, HotLedger.filter, ready, healthy, pinned, wallet, signer, sighash,
    resident, expired, noDelay, ledger]
  unfold S25.Node.commitLatches
  exact ⟨rfl, rfl, rfl⟩

theorem propose_assemble_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv) (member : Digest) :
    S25State.proposeStep cfg member state env = S25.Node.step cfg state env (.proposeAssemble member) := rfl

theorem handoff_effect_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv) (id : Nat) :
    S25State.handoffStep cfg id state env = S25.Node.step cfg state env (.handoffEffect id) := rfl

theorem observe_settlement_agrees (cfg : S25.Config) (state : NodeState) (env : StepEnv) (tx : VerifiedTx) :
    S25State.settleStep cfg tx state env = S25.Node.step cfg state env (.observeSettlement tx) := rfl

/-- The fence commits exactly the core handoff step, with the backend answer still unknown. -/
theorem handoff_check_is_core_step (cfg : S25.Config) (id : Nat) (view : ChainView) (kind : Handoff)
    (state : NodeState) (env : StepEnv) (next : NodeState) (tx : Finalized)
    (checked : S25State.handoffCheck cfg id view kind state env = some (next, tx)) :
    let result := S25State.handoffStep cfg id state { env with preflight := { view with result := .unknown } }
    result.state = next ∧ result.effects = [.handoff kind tx .unknown] := by
  intro result
  unfold S25State.handoffCheck at checked
  simp only at checked
  split at checked
  · rename_i found exact effects
    by_cases same : found = kind
    · subst same
      simp at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact ⟨rfl, effects⟩
    · simp [same] at checked
  · contradiction

/-- Every handoff the fence can commit has an eligible resident origin and the exact
    finalized transaction the core checked. -/
theorem handoff_check_has_eligible_origin (cfg : S25.Config) (id : Nat) (view : ChainView) (kind : Handoff)
    (state : NodeState) (env : StepEnv) (next : NodeState) (tx : Finalized)
    (checked : S25State.handoffCheck cfg id view kind state env = some (next, tx)) :
    EligibleOrigin cfg state (({ env with preflight := { view with result := .unknown } } : StepEnv).effective state)
      (.handoff kind tx .unknown) tx.member := by
  obtain ⟨_, effects⟩ := handoff_check_is_core_step cfg id view kind state env next tx checked
  refine stepAuthorityHasOrigin cfg state _ (.handoffEffect id) _ tx.member ?_ rfl
  change _ ∈ (S25State.handoffStep cfg id state _).effects
  rw [effects]
  exact List.mem_singleton_self _

theorem retirement_latches (s : NodeState) (v : ChainView) :
    (s.retirementPass v).armed = s.armed ∧ (s.retirementPass v).lockedDown = s.lockedDown ∧
      (s.retirementPass v).poisoned = s.poisoned := by
  unfold NodeState.retirementPass
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- `L2(f)`: a Hot proposal raced by arm, Lockdown or poison cannot pass the fence. -/
theorem hot_handoff_needs_unarmed_live_node (cfg : S25.Config) (id : Nat) (view : ChainView) (kind : Handoff)
    (state : NodeState) (env : StepEnv) (next : NodeState) (tx : Finalized)
    (checked : S25State.handoffCheck cfg id view kind state env = some (next, tx))
    (hot : tx.member.txClass = .hot) :
    state.armed = false ∧ state.lockedDown = false ∧ state.poisoned = false := by
  obtain ⟨c, _, same, eligible, _⟩ := handoff_check_has_eligible_origin cfg id view kind state env next tx checked
  have role : c.role = .hot := by simp [Candidate.role, same, hot]
  obtain ⟨armed, locked, poisoned⟩ := retirement_latches state
    ((({ env with preflight := { view with result := .unknown } } : StepEnv).effective state).preflight)
  unfold Candidate.eligible at eligible
  simp only [role, armed, locked, poisoned, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at eligible
  exact ⟨eligible.2.1.1.1.1.1.2, eligible.2.1.1.1.1.1.1, eligible.1.2⟩

theorem mark_exposed_rows (ledger : HotLedger) (id : Digest) (r : Reservation)
    (mem : r ∈ (ledger.markExposed id).rows) (member : r.member = id) : r.exposed = true := by
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp mem
  unfold Reservation.withExposure at member ⊢
  split <;> simp_all

/-- `POL-18`: a Hot handoff exposes the member's charge, with or without a local share. -/
theorem core_hot_handoff_exposes (cfg : S25.Config) (s : NodeState) (env : StepEnv) (id : Nat) (h : BackendHandoff)
    (emitted : h ∈ (s.handoff cfg env id).effects) (hot : h.tx.member.txClass = .hot)
    (r : Reservation) (mem : r ∈ (s.handoff cfg env id).state.ledger.rows) (member : r.member = h.tx.member.commitId) :
    r.exposed = true := by
  generalize hT : s.handoff cfg env id = T at emitted mem
  unfold NodeState.handoff at hT
  simp only [Id.run, pure, Transition.refuse] at hT
  repeat' split at hT
  all_goals subst hT
  all_goals simp at emitted
  all_goals
    rename_i _ _ proposal _ _ c _ current _ _ ev _ checked _ _ _ _ isHot
    subst emitted
    have compatible : c.checked = proposal.evidence.exact.member := by
      by_cases eq : c.checked = proposal.evidence.exact.member
      · exact eq
      · simp [eq] at current
    have evidence : ev.exact = proposal.evidence.exact := by
      by_cases eq : ev.exact = proposal.evidence.exact
      · exact eq
      · simp [FinalEvidence.checks, eq] at checked
    have role : c.role = .hot := by
      simpa [Candidate.role, compatible, ← evidence] using hot
    simp only [role] at isHot
    first
      | contradiction
      | apply mark_exposed_rows _ c.id r
        · simpa [NodeState.markExposed, NodeState.updateCandidate] using mem
        · simp [Candidate.id, compatible, ← evidence, member]

theorem handoffs_retain_no_relay (s : NodeState) (env : StepEnv) (hs : List BackendHandoff) :
    s.retainFailedRelay env (hs.map (fun h => Effect.handoff h.kind h.tx h.outcome)) = s := by
  unfold NodeState.retainFailedRelay
  split
  · rfl
  · have none : ∀ l : List BackendHandoff, l.filterMap (fun _ => (none : Option (NodeId × Request × Nat))) = [] := by
      intro l; induction l <;> simp_all
    simp only [List.filterMap_map, Function.comp_def, none, List.head?_nil]

theorem step_handoff_ledger (cfg : S25.Config) (s : NodeState) (env : StepEnv) (id : Nat) (e : Effect)
    (emitted : e ∈ (S25.Node.step cfg s env (.handoffEffect id)).effects) :
    let T := (s.retirementPass (env.effective s).preflight).handoff cfg (env.effective s) id
    ∃ h ∈ T.effects, e = .handoff h.kind h.tx h.outcome ∧
      (S25.Node.step cfg s env (.handoffEffect id)).state.ledger = T.state.ledger := by
  intro T
  simp only [S25.Node.step, S25.Node.stepWith, Action.channel, Action.linkRefused, Action.publicIngress, Bool.false_and,
    Bool.false_eq_true, ite_false, S25.Node.run] at emitted ⊢
  unfold S25.Node.commitLedger at emitted ⊢
  split at emitted
  · rename_i ok
    simp only [Transition.mapEffects] at ok emitted ⊢
    simp only [ok, ite_true] at emitted ⊢
    obtain ⟨h, mem, rfl⟩ := List.mem_map.mp emitted
    refine ⟨h, mem, rfl, ?_⟩
    unfold S25.Node.commitLatches
    simp only [handoffs_retain_no_relay]
    rfl
  · simp [Transition.refuse] at emitted

/-- `POL-18` at the runtime fence: a committed Hot handoff exposes the charge even for a
    remote-only quorum, before and whatever the backend later answers. -/
theorem remote_only_hot_handoff_exposes (cfg : S25.Config) (id : Nat) (view : ChainView) (kind : Handoff)
    (state : NodeState) (env : StepEnv) (next : NodeState) (tx : Finalized)
    (checked : S25State.handoffCheck cfg id view kind state env = some (next, tx))
    (hot : tx.member.txClass = .hot) (r : Reservation) (mem : r ∈ next.hotLedger)
    (member : r.member = tx.member.commitId) : r.exposed = true := by
  obtain ⟨stateEq, effects⟩ := handoff_check_is_core_step cfg id view kind state env next tx checked
  have emitted : Effect.handoff kind tx .unknown ∈ (S25State.handoffStep cfg id state
      { env with preflight := { view with result := .unknown } }).effects := by
    rw [effects]; exact List.mem_singleton_self _
  obtain ⟨h, hmem, heq, ledger⟩ := step_handoff_ledger cfg state _ id _ emitted
  injection heq with _ same _
  rw [← stateEq] at mem
  change r ∈ (S25State.handoffStep cfg id state _).state.ledger.rows at mem
  rw [S25State.handoffStep, ledger] at mem
  exact core_hot_handoff_exposes cfg _ _ id h hmem (same ▸ hot) r mem (same ▸ member)

/-- A refused core handoff leaves the state it was given unchanged. -/
theorem refused_handoff_unchanged (cfg : S25.Config) (s : NodeState) (env : StepEnv) (id : Nat)
    (refused : (s.handoff cfg env id).effects = []) : (s.handoff cfg env id).state = s := by
  generalize hT : s.handoff cfg env id = T at refused ⊢
  unfold NodeState.handoff at hT
  simp only [Id.run, pure, Transition.refuse] at hT
  repeat' split at hT
  all_goals subst hT
  all_goals first | rfl | simp at refused

/-- A stale check opens no write, before or after poison. -/
theorem stale_handoff_writes_nothing (cfg : S25.Config) (id : Nat) (view : ChainView) (kind : Handoff)
    (state : NodeState) (env : StepEnv) (snap : Poison.Snapshot) (write : Option α)
    (stale : S25State.handoffCheck cfg id view kind state env = none) :
    Locks.gatedWrite (m := Id) (pure snap) (S25State.handoffCheck cfg id view kind state env).isSome
      (pure write) = none := by
  rw [stale]
  rfl

/-- `DUR-31`: the backend answer never changes exposure, authority, history or arm,
    and only a successful broadcast changes any candidate. -/
theorem backend_result_scope (s : NodeState) (id : Nat) (result : BackendResult) :
    let t := s.recordBackendResult id result
    t.ledger = s.ledger ∧ t.retainedHistory = s.retainedHistory ∧ t.armed = s.armed ∧
      t.effectJournal.rows = s.effectJournal.rows ∧ t.effectJournal.handoffs = s.effectJournal.handoffs ∧
      t.effectJournal.proposals = s.effectJournal.proposals ∧
      (result ≠ .broadcast → t.candidates = s.candidates) := by
  intro t
  unfold t NodeState.recordBackendResult
  simp only [Id.run, pure]
  have refused : (BackendResult.refused == BackendResult.broadcast) = false := rfl
  have unknown : (BackendResult.unknown == BackendResult.broadcast) = false := rfl
  cases result <;> (repeat' split) <;> simp_all [EffectJournal.setResult, NodeState.updateCandidate]

/-- `DUR-38`: an export needs an authenticated, authorized session for this vault and parent,
    current pre-witness evidence and an effective time strictly past the local horizon. -/
theorem export_guards (cfg : S25.Config) (s : NodeState) (env : StepEnv) (c : Candidate) (final : FinalEvidence)
    (recipient : Nat) (exported : c.finalHandoff cfg s env final = some (.exportParent recipient)) :
    ∃ session, env.preflight.operator = some session ∧ session.recipient = recipient ∧
      session.wallet = cfg.policy.wallet ∧ session.parent = c.checked.txid ∧ session.authenticated = true ∧ session.authorized = true ∧
      s.overlayDeadline + cfg.policy.deliveryHorizon < env.nowEff ∧
      (env.preflight.preWitness == some ⟨c.gen, c.checked, env.preflight.stamp⟩) = true ∧ c.role = .escape := by
  unfold Candidate.finalHandoff at exported
  cases role : c.role <;> simp only [role] at exported
  · split at exported <;> simp at exported
  · cases hop : env.preflight.operator with
    | none =>
      simp only [hop] at exported
      repeat' split at exported
      all_goals simp_all
    | some session =>
      cases provisioned : cfg.policy.escapeOperator with
      | none =>
        simp only [hop, provisioned] at exported
        repeat' split at exported
        all_goals simp_all
      | some operator =>
        simp only [hop, provisioned] at exported
        repeat' split at exported
        all_goals simp_all [NodeState.pastHorizon, OperatorSession.bound]
  · split at exported <;> simp at exported

/-- `SPN-33`: only checked presence settles. Settlement keeps the ledger and history,
    never touches an Escape and never clears a terminal mark. -/
theorem settlement_scope (cfg : S25.Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) :
    let t := (s.settle cfg env v).state
    (v.checked env = false → t = s) ∧ t.ledger = s.ledger ∧ t.retainedHistory = s.retainedHistory ∧
      ∃ f : Candidate → Candidate, t.candidates = s.candidates.map f ∧
        ∀ c, f c = { c with terminal := (f c).terminal } ∧ (c.terminal = true → (f c).terminal = true) ∧
          (c.role = .escape → f c = c) := by
  intro t
  unfold t NodeState.settle
  split
  · refine ⟨fun _ => rfl, rfl, rfl, id, by simp, fun c => ⟨rfl, id, fun _ => rfl⟩⟩
  · rename_i checked
    refine ⟨fun h => by simp [h] at checked, rfl, rfl, _, rfl, fun c => ?_⟩
    split
    · rename_i marked
      refine ⟨rfl, fun _ => rfl, fun escape => ?_⟩
      rw [Bool.and_eq_true, escape] at marked
      exact absurd marked.1 (by decide)
    · exact ⟨rfl, id, fun _ => rfl⟩

/-- The node's submissions use links of its own poison guard. -/
theorem guarded_port_links (shared : S25State.Shared) (client : Rpc.Client) (endpoint auth : String)
    (openOperator : Digest → IO (Option S25Assembly.Operator)) :
    S25Assembly.guarded shared client endpoint auth openOperator =
      S25Assembly.core client (Rpc.linkedCore endpoint auth shared.link) openOperator := rfl

theorem linked_core_posts_through_guard (endpoint auth : String) (link : Http.Linker) (path : String)
    (payload : ByteArray) (limit millis : Nat) (fence : Http.WriteFence) :
    (Rpc.linkedCore endpoint auth link).post path payload limit millis fence =
      Http.post endpoint path auth payload limit millis fence (some link) := rfl

/-- Numeric backends with locked credentials use the same poison guard for submissions. -/
theorem guarded_locked_port_links (shared : S25State.Shared) (client : Rpc.Client)
    (endpoint : String) (auth : Secret.Locked) (openOperator : Digest → IO (Option S25Assembly.Operator)) :
    let post := fun path payload limit millis fence =>
      Http.postBackend endpoint path (liftM auth.forExchange) payload limit millis fence shared.link
    S25Assembly.guardedLocked shared client endpoint auth openOperator =
      S25Assembly.core client { client with post } openOperator := rfl

/-- The broadcast attempt hands the backend exactly the witnessed proposal, in a wiped scope. -/
theorem broadcast_hands_exact_bytes (cfg : S25.Config) (port : S25Assembly.Port)
    (operator : Option S25Assembly.Operator) (tx : Finalized) (fence : Http.WriteFence) :
    S25Assembly.deliver cfg port operator .broadcast tx fence =
      Secret.withBytes (S25Assembly.witnessed tx) (fun bytes => port.submit bytes fence) := rfl

/-! ## Every write of the store is a proved transition (`F-1`)

The runtime never runs `Node.step` under one fixed configuration. It splits a request into the
seven steps of `S25Core.Node`, hands each call its own evidence in place of the four oracles,
makes three direct writes, and reads both latches from the guard and never from the store.
The theorems below place each of these inside `Reachable`. -/

/-- The evidence one worker hands the core for one call. -/
def callEvidence (auth : S25Ingress.Authentication) (carrier : Digest) (pin : PinVerdict) : Evidence :=
  ⟨fun _ _ => auth.valid, fun _ => auth.signatureTag, fun _ => carrier, fun _ => pin⟩

/-- A worker's configuration is the sealed one with that call's evidence, whatever evidence
    the configuration it started from carried. -/
theorem evidence_is_sealed_config (cfg : S25.Config) (base : Evidence) (auth : S25Ingress.Authentication)
    (carrier : Digest) (pin : PinVerdict) :
    S25Ingress.evidence cfg auth carrier pin = cfg.withEvidence (callEvidence auth carrier pin) ∧
      S25Ingress.evidence (cfg.withEvidence base) auth carrier pin =
        cfg.withEvidence (callEvidence auth carrier pin) :=
  ⟨rfl, rfl⟩

/-- `result` is one call of the core on `state` under the sealed configuration with some
    evidence, and the call leaves both latches to the guard. -/
def CoreCall (cfg : S25.Config) (state : NodeState) (result : StepResult) : Prop :=
  ∃ (evidence : Evidence) (call : NodeCall),
    call.latchFree ∧ result = call.result (cfg.withEvidence evidence) state

theorem CoreCall.of (cfg : S25.Config) (evidence : Evidence) (state : NodeState) (call : NodeCall)
    (free : call.latchFree := by simp [NodeCall.latchFree, NodeCall.action]) :
    CoreCall cfg state (call.result (cfg.withEvidence evidence) state) :=
  ⟨evidence, call, free, rfl⟩

/-- Every step the runtime commits to the store is one latch-free call of the core, whichever
    evidence its worker's configuration carries: the store's own steps, the request steps of
    ingress, and the two halves of a channel message. `S25Partial.onLink` only names the link in
    the environment, which is any environment here. -/
theorem store_steps_are_calls (cfg : S25.Config) (evidence : Evidence) (state : NodeState) (env : StepEnv) :
    let worker := cfg.withEvidence evidence
    CoreCall cfg state (S25State.pruneStep worker state env) ∧
    (∀ observed point script, CoreCall cfg state (S25State.alertStep worker state env observed point script)) ∧
    (∀ tx, CoreCall cfg state (S25State.settleStep worker tx state env)) ∧
    (∀ member mode, CoreCall cfg state (S25State.authorizeStep worker member mode state env)) ∧
    (∀ id, CoreCall cfg state (S25State.dispatchStep worker id state env)) ∧
    (∀ member, CoreCall cfg state (S25State.proposeStep worker member state env)) ∧
    (∀ id, CoreCall cfg state (S25State.handoffStep worker id state env)) ∧
    (∀ token, CoreCall cfg state (S25State.acquireSpendStep worker state token)) ∧
    (∀ token, CoreCall cfg state (S25State.releaseSpendStep worker state token)) ∧
    (∀ row, CoreCall cfg state (S25State.markRelayedStep worker row state)) ∧
    (∀ row handedOff, CoreCall cfg state (S25.Node.stepReleaseRelay worker state env row handedOff)) ∧
    (∀ token request phase, CoreCall cfg state (S25Ingress.rulingStep worker token request phase state env)) ∧
    (∀ token request, CoreCall cfg state (S25Ingress.beginSpend worker token request state env)) ∧
    (∀ token request auth, CoreCall cfg state (S25Ingress.unwindSpend worker token request auth state)) ∧
    (∀ claim unwind, CoreCall cfg state (S25Ingress.alternateStep worker claim unwind state env)) ∧
    (∀ token request, CoreCall cfg state (S25Ingress.beginRefresh worker token request state env)) ∧
    (∀ token request subordinated unwind,
      CoreCall cfg state (S25Ingress.finishRefresh worker token request subordinated unwind state env)) ∧
    (∀ token header, CoreCall cfg state (S25Ingress.channelAdmissionStep worker token header state env)) ∧
    (∀ token header admission request,
      CoreCall cfg state (S25Ingress.resumeRelay worker token header admission request state env)) ∧
    (∀ header msg, CoreCall cfg state (S25Partial.admittedStep worker header msg state env)) :=
  ⟨.of cfg evidence state (.step env .prunePass),
    fun observed point script => .of cfg evidence state (.step env (.recordAlert observed point script)),
    fun tx => .of cfg evidence state (.step env (.observeSettlement tx)),
    fun member mode => .of cfg evidence state (.step env (.authorizePartial member mode)),
    fun id => .of cfg evidence state (.step env (.dispatchPartial id)),
    fun member => .of cfg evidence state (.step env (.proposeAssemble member)),
    fun id => .of cfg evidence state (.step env (.handoffEffect id)),
    fun token => .of cfg evidence state (.step S25Clock.noInput (.acquireSpendToken token)),
    fun token => .of cfg evidence state (.step S25Clock.noInput (.releaseSpendToken token)),
    fun row => .of cfg evidence state (.markRelayed S25Clock.noInput row),
    fun row handedOff => .of cfg evidence state (.releaseRelay env row handedOff),
    fun token request phase => .of cfg evidence state (.step env (.rulingSpend token request phase)),
    fun token request => .of cfg evidence state (.step env (.rulingSpend token request .begin)),
    fun token request auth => .of cfg (callEvidence auth _ .invalid) state
      (.step S25Clock.noInput (.rulingSpend token request .unwind)),
    fun claim unwind => .of cfg evidence state (.step env (.completeAlternate claim unwind)),
    fun token request => .of cfg evidence state (.beginRefresh env request token),
    fun token request subordinated unwind =>
      .of cfg evidence state (.endRefresh env request token subordinated unwind),
    fun token header => .of cfg evidence state (.channelGuard env header _ token),
    fun token header admission request =>
      .of cfg evidence state (.admittedRelay env header request token (admission == .stale)),
    fun header msg => .of cfg evidence state (.admittedPartial env header msg)⟩

/-- Every call the runtime commits for a peer's message is one that
    `peerCallCannotCloseEscapeWindow` covers: the two halves of the message, the permit, the ruling
    or the refresh of a relayed request with its unwinding, the alternate Carrier, and the marks of
    the request's own relay. `bindRuling`, the one write among them, is under
    `writeKeepsEscapeHeld`. -/
theorem relayed_steps_are_peer_calls (cfg : S25.Config) (evidence : Evidence) (state : NodeState)
    (env : StepEnv) :
    let worker := cfg.withEvidence evidence
    let peer := fun result => ∃ (evidence : Evidence) (call : NodeCall),
      call.peer = true ∧ result = call.result (cfg.withEvidence evidence) state
    (∀ token header, peer (S25Ingress.channelAdmissionStep worker token header state env)) ∧
    (∀ token header admission request,
      peer (S25Ingress.resumeRelay worker token header admission request state env)) ∧
    (∀ header msg, peer (S25Partial.admittedStep worker header msg state env)) ∧
    (∀ token, peer (S25State.acquireSpendStep worker state token)) ∧
    (∀ token, peer (S25State.releaseSpendStep worker state token)) ∧
    (∀ token request, peer (S25Ingress.beginSpend worker token request state env)) ∧
    (∀ token request phase, peer (S25Ingress.rulingStep worker token request phase state env)) ∧
    (∀ token request auth, peer (S25Ingress.unwindSpend worker token request auth state)) ∧
    (∀ claim unwind, peer (S25Ingress.alternateStep worker claim unwind state env)) ∧
    (∀ token request, peer (S25Ingress.beginRefresh worker token request state env)) ∧
    (∀ token request subordinated unwind,
      peer (S25Ingress.finishRefresh worker token request subordinated unwind state env)) ∧
    (∀ row, peer (S25State.markRelayedStep worker row state)) ∧
    (∀ row handedOff, peer (S25.Node.stepReleaseRelay worker state env row handedOff)) :=
  ⟨fun token header => ⟨evidence, .channelGuard env header _ token, rfl, rfl⟩,
    fun token header admission request =>
      ⟨evidence, .admittedRelay env header request token (admission == .stale), rfl, rfl⟩,
    fun header msg => ⟨evidence, .admittedPartial env header msg, rfl, rfl⟩,
    fun token => ⟨evidence, .step S25Clock.noInput (.acquireSpendToken token), rfl, rfl⟩,
    fun token => ⟨evidence, .step S25Clock.noInput (.releaseSpendToken token), rfl, rfl⟩,
    fun token request => ⟨evidence, .step env (.rulingSpend token request .begin), rfl, rfl⟩,
    fun token request phase => ⟨evidence, .step env (.rulingSpend token request phase), rfl, rfl⟩,
    fun token request auth =>
      ⟨callEvidence auth _ .invalid, .step S25Clock.noInput (.rulingSpend token request .unwind), rfl, rfl⟩,
    fun claim unwind => ⟨evidence, .step env (.completeAlternate claim unwind), rfl, rfl⟩,
    fun token request => ⟨evidence, .beginRefresh env request token, rfl, rfl⟩,
    fun token request subordinated unwind =>
      ⟨evidence, .endRefresh env request token subordinated unwind, rfl, rfl⟩,
    fun row => ⟨evidence, .markRelayed S25Clock.noInput row, rfl, rfl⟩,
    fun row handedOff => ⟨evidence, .releaseRelay env row handedOff, rfl, rfl⟩⟩

/-- The state a write fence commits is the state of one latch-free call of the core: the
    partial fence's refused dispatch, and the handoff fence's handoff. -/
theorem fence_writes_are_calls (cfg : S25.Config) (evidence : Evidence) (state : NodeState) (env : StepEnv)
    (next : NodeState) :
    let worker := cfg.withEvidence evidence
    (∀ entry, (S25State.partialWriteCheck worker entry state env).2 = some next →
      ∃ result, CoreCall cfg state result ∧ next = result.state) ∧
    (∀ id view kind tx, S25State.handoffCheck worker id view kind state env = some (next, tx) →
      ∃ result, CoreCall cfg state result ∧ next = result.state) := by
  refine ⟨fun entry refused => ?_, fun id view kind tx checked => ?_⟩
  · unfold S25State.partialWriteCheck at refused
    dsimp only at refused
    repeat' split at refused
    all_goals first
      | exact ⟨_, .of cfg evidence state (.step { env with transport := .retry } (.dispatchPartial entry.id)),
          (Option.some.inj refused).symm⟩
      | cases refused
  · exact ⟨_, .of cfg evidence state
        (.step { env with preflight := { view with result := .unknown } } (.handoffEffect id)),
      (handoff_check_is_core_step _ id view kind state env next tx checked).1.symm⟩

/-- `next` is one write of the store on `state`, and an admissible one. -/
def CoreWrite (state next : NodeState) : Prop :=
  ∃ write : NodeWrite, write.store ∧ write.admissible state ∧ next = write.apply state

/-- A ruling's worker leaves the store alone or rebinds one unretired ruling intent it holds. -/
theorem bind_ruling_is_store_write (cfg : S25.Config) (state : NodeState) (token : SpendToken) (request : SpendRequest)
    (tag carrier : Digest) (pin : PinVerdict) :
    state.bindRuling cfg token request tag carrier pin = state ∨
      CoreWrite state (state.bindRuling cfg token request tag carrier pin) := by
  have shape : ∀ next, next = state.bindRuling cfg token request tag carrier pin →
      next = state ∨ CoreWrite state next := by
    intro next eq
    unfold NodeState.bindRuling at eq
    split at eq
    · exact .inl eq
    · split at eq
      · exact .inl eq
      · rename_i intent found
        have holds := List.find?_some found
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at holds
        exact .inr ⟨.bindIntent intent carrier (pin == .duress) _, trivial,
          ⟨List.mem_of_find?_eq_some found, holds.1.1.2, holds.1.2⟩, eq⟩
  exact shape _ rfl

/-- The outcome of a partial and the answer of the backend are writes of the store. -/
theorem recorded_outcomes_are_store_writes (state : NodeState) :
    (∀ entry outcome, CoreWrite state (state.recordPartialDispatch entry outcome)) ∧
    (∀ id result, CoreWrite state (state.recordBackendResult id result)) :=
  ⟨fun entry outcome => ⟨.partialDispatch entry outcome, trivial, trivial, rfl⟩,
    fun id result => ⟨.backendResult id result, trivial, trivial, rfl⟩⟩

/-- Reading the store under the guard is the guard's own write of both latches and the heartbeat. -/
theorem overlay_is_guard_write (view : Poison.Snapshot) (state : NodeState) :
    view.applyTo state = NodeWrite.apply state (.latches view.locked view.poisoned view.heartbeat) := rfl

/-- The guard raises a latch and never lowers one. -/
def GuardGrows (before after : Poison.Snapshot) : Prop :=
  (before.locked = true → after.locked = true) ∧ (before.poisoned = true → after.poisoned = true)

/-- Both publications the runtime makes through `Poison.State.publish` only raise latches. -/
theorem guard_publications_grow (view : Poison.Snapshot) (due : Bool) (raw : UInt64) :
    GuardGrows view (view.deadline due raw) ∧ GuardGrows view view.close :=
  ⟨⟨fun locked => by simp [Poison.Snapshot.deadline, locked], id⟩, fun _ => rfl, fun _ => rfl⟩

/-- The running node: the word its guard has published beside its store. The guard starts from
    the persisted latches and only raises them. Every store transaction reads the store under
    the guard's word and writes back one latch-free call or one write of the store. -/
inductive Runtime (cfg : S25.Config) : Poison.Snapshot → NodeState → Prop where
  | start (view : Poison.Snapshot) : Runtime cfg view (S25Config.initial cfg)
  | publish {view store} (next : Poison.Snapshot) : Runtime cfg view store → GuardGrows view next →
      Runtime cfg next store
  | call {view store} (evidence : Evidence) (call : NodeCall) : Runtime cfg view store → call.latchFree →
      Runtime cfg view (call.result (cfg.withEvidence evidence) (view.applyTo store)).state
  | write {view store} (write : NodeWrite) : Runtime cfg view store → write.store →
      write.admissible (view.applyTo store) → Runtime cfg view (write.apply (view.applyTo store))

/-- `F-1`: whatever the guard and the store hold together, the state a transaction reads is one
    the core proofs reach. -/
theorem runtime_reachable {cfg : S25.Config} {view : Poison.Snapshot} {store : NodeState}
    (run : Runtime cfg view store) : Reachable cfg (view.applyTo store) := by
  induction run with
  | start view =>
    have closed : NodeWrite.admissible (S25.Node.initial cfg) (.latches view.locked view.poisoned view.heartbeat) :=
      And.intro (fun locked => by cases locked) (fun poisoned => by cases poisoned)
    exact Reachable.write .initial _ closed
  | @publish view store next _ grows reach =>
    exact reach.write (.latches next.locked next.poisoned next.heartbeat) grows
  | @call view store evidence c _ free reach =>
    obtain ⟨locked, poisoned⟩ := callLatchFrame (cfg.withEvidence evidence) (view.applyTo store) c free
    have kept : NodeWrite.admissible (c.result (cfg.withEvidence evidence) (view.applyTo store)).state
        (.latches view.locked view.poisoned view.heartbeat) :=
      And.intro (fun after => locked.symm.trans after) (fun after => poisoned.symm.trans after)
    exact (reach.call evidence c).write _ kept
  | @write view store w _ isStore admissible reach =>
    obtain ⟨locked, poisoned⟩ := writeLatchFrame (view.applyTo store) w isStore
    have kept : NodeWrite.admissible (w.apply (view.applyTo store))
        (.latches view.locked view.poisoned view.heartbeat) :=
      And.intro (fun after => locked.symm.trans after) (fun after => poisoned.symm.trans after)
    exact (reach.write w admissible).write _ kept

/-- `F-1`: the state a transaction reads keeps the ledger limit, the charge bound, the schedule
    and the verified history. -/
theorem runtime_invariants {cfg : S25.Config} {view : Poison.Snapshot} {store : NodeState}
    (run : Runtime cfg view store) : NodeInv cfg (view.applyTo store) :=
  reachableInv cfg (runtime_reachable run)

/-- `F-1`: one more call from the state a transaction reads, under any evidence, keeps the
    invariants, never reopens a latch, emits nothing once poisoned, authorizes only an Escape
    once locked down and nothing Hot once armed, and authorizes only an accepted, user-signed
    member with an eligible resident candidate behind it. -/
theorem runtime_call_safe {cfg : S25.Config} {view : Poison.Snapshot} {store : NodeState}
    (run : Runtime cfg view store) (evidence : Evidence) (call : NodeCall) :
    let state := view.applyTo store
    let result := call.result (cfg.withEvidence evidence) state
    NodeInv cfg result.state ∧
    (view.locked = true → result.state.lockedDown = true) ∧
    (view.poisoned = true → result.state.poisoned = true ∧ result.effects = []) ∧
    (state.armed = true → result.state.armed = true) ∧
    ∀ e ∈ result.effects, ∀ tx ∈ e.authorizedMember,
      EligibleOrigin cfg state (call.env.effective state) e tx ∧
      tx ∈ state.retainedHistory.accepted ∧ tx.userSigOk cfg = true ∧
      (view.locked = true → tx.txClass = .escape) ∧ (state.armed = true → tx.txClass ≠ .hot) := by
  intro state result
  have reach := runtime_reachable run
  obtain ⟨locked, poisoned, armed, quiet⟩ := callLaw2 cfg state evidence call
  refine ⟨reachableInv cfg (reach.call evidence call), locked,
    fun poison => ⟨poisoned poison, quiet poison⟩, fun previous => (armed previous).1, ?_⟩
  intro e emitted tx authority
  obtain ⟨accepted, signed, _⟩ := callLaw6 cfg reach evidence call e emitted tx authority
  exact ⟨callAuthorityHasOrigin cfg state evidence call e tx emitted authority, accepted, signed,
    fun lock => callLockdownOnlyEscape cfg state evidence call lock e emitted tx authority,
    fun previous => (armed previous).2 e emitted tx authority⟩

end Node.S25Agreement
