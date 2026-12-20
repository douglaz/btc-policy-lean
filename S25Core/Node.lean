prelude
import S25Core.Carrier
import S25Core.Release
import S25Core.Public

namespace S25

def Action.channel : Action → Bool
  | .receiveRelay .. | .receivePartial .. => true
  | _ => false

def Action.publicIngress : Action → Bool
  | .ingressSpend .. | .ingressRefresh .. | .receiveRelay .. | .receivePartial .. => true
  | _ => false

def Action.finishedChannelTokens (action : Action) (s : NodeState) : List SpendToken :=
  match action with
  | .receiveRelay _ (.spend _) token =>
    if token.surface == .channel then (s.releaseToken token).inFlightTokens else s.inFlightTokens
  | _ => s.inFlightTokens

/-- The envelope sender a channel action names. -/
def Action.sender : Action → Option NodeId
  | .receiveRelay header .. | .receivePartial header .. => some header.peer
  | _ => none

/-- A channel message on a connection whose handshake the manifest does not pin. -/
def Action.linkRefused (policy : Policy) (self : NodeId) (link : Link) (action : Action) : Bool :=
  action.channel && !policy.pinsLink self link

def ChannelHeader.envelopeRefusal (h : ChannelHeader) (cfg : Config) (link : Link) : Option Refusal :=
  if !h.canonical || h.nonce.length != 16 then some .malformed
  else if h.revision != 5 then some .protocolVersion
  else if !h.walletOk then some .channelWallet
  else if !h.manifestOk then some .channelManifest
  else if !h.recipientOk then some .channelRecipient
  else if h.peer == cfg.member.node || !cfg.policy.members.any (fun m => m.node == h.peer) ||
      !cfg.policy.bindsSender h.peer link then
    some .channelSender
  else if !h.authOk then some .channelAuth
  else none

def ChannelHeader.stale (h : ChannelHeader) (water : Nat) : Bool :=
  h.sentAt + 300 < water || h.sentAt > water + 60

def NodeState.checkAuthenticatedChannel (s : NodeState) (capacity : Nat) (env : StepEnv)
    (h : ChannelHeader) : Except (Transition Empty) NodeState :=
  let water := max (max s.chanHighWater env.chanHighWater) env.rawWall
  let s := { s with chanHighWater := water }
  let rate := max (h.quotaRetry.getD 1) 1
  if h.stale water then
    let stale := s.recordStaleWith capacity h.peer water (Int.ofNat h.sentAt - Int.ofNat water)
    if h.quotaRetry.isSome then .error ⟨stale, .rateLimited rate, []⟩
    else .error (.refuse stale .channelStale)
  else
    let live := s.channelReplay.filter (fun (_, _, sentAt) => water ≤ sentAt + 300)
    let s := { s with channelReplay := live }
    if live.any (fun (peer, nonce, _) => peer == h.peer && nonce == h.nonce) then
      .error (.refuse s .channelReplay)
    else if h.quotaRetry.isSome then .error ⟨s, .rateLimited rate, []⟩
    else
      let next := { s with channelReplay := (h.peer, h.nonce, h.sentAt) :: live }
      if !h.knownType then .error (.refuse next .channelType)
      else if !h.payloadOk then .error (.refuse next .channelPayload)
      else .ok next

def NodeState.checkChannel (cfg : Config) (s : NodeState) (env : StepEnv)
    (h : ChannelHeader) : Except (Transition Empty) NodeState :=
  match h.envelopeRefusal cfg env.link with
  | some reason => .error (.refuse s reason)
  | none => s.checkAuthenticatedChannel cfg.limits.alerts env h

def Effect.publicView : Effect → Option PublicEffect
  | .relay recipient _ bytes => some (.relay recipient bytes)
  | .authority _ => none
  | .wirePartial recipient _ outcome => some (.partialDelivery recipient 1263 outcome)
  | .handoff .broadcast tx outcome => some (.broadcast tx.member.txid outcome)
  | .handoff (.exportParent recipient) tx outcome => some (.exportParent recipient tx.member.txid outcome)

namespace Node

def initial (cfg : Config) : NodeState :=
  { ledger := HotLedger.empty cfg.policy.hotMaxWindow
    peerDiagState := (NodeState.peerIds cfg).map (fun peer => (peer, {})) }

def runRelay (cfg : Config) (env : StepEnv) (header : ChannelHeader) (req : Request) (token : SpendToken) :
    Except (Transition Empty) NodeState → Transition Effect
  | .ok next => (next.receiveRelay cfg env header.peer req token).mapEffects (fun r =>
      .relay r.recipient r.request r.wireBytes)
  | .error refusal =>
    if refusal.reply == .refused .channelStale then
      (refusal.state.staleRelay cfg env header req token).withoutEffects
    else refusal.withoutEffects

def run (cfg : Config) (s : NodeState) (env : StepEnv) : Action → Transition Effect
  | .acquireSpendToken t => (s.acquire cfg t).withoutEffects
  | .releaseSpendToken t => ⟨s.releaseToken t, .ok, []⟩
  | .ingressSpend token req =>
    if token.surface != .sign then .refuse s .saturated
    else (s.ingressSpend cfg env token req).mapEffects (fun r => .relay r.recipient r.request r.wireBytes)
  | .ingressRefresh req =>
    (s.ingressRefresh cfg env req).mapEffects (fun r => .relay r.recipient r.request r.wireBytes)
  | .rulingSpend token req phase =>
    let work := match phase with
      | .begin => s.beginRuling cfg env token req
      | .finish => s.endRuling cfg env token req false
      | .unwind => s.endRuling cfg env token req true
    work.mapEffects (fun r => .relay r.recipient r.request r.wireBytes)
  | .completeAlternate claim unwind =>
    (s.completeAlternate cfg env claim unwind).withoutEffects
  | .receiveRelay header req token =>
    runRelay cfg env header req token (s.checkChannel cfg env header)
  | .deadlineTick => ⟨s.deadlineTick env, .ok, []⟩
  | .poisonLatch => ⟨s, .ok, []⟩
  | .authorizePartial member mode =>
    ((s.retirementPass env.preflight).authorize cfg env member mode).mapEffects Effect.authority
  | .dispatchPartial id => (s.dispatch env id).mapEffects (fun p => .wirePartial p.recipient p.message p.outcome)
  | .dispatchRelay nonce =>
    (s.dispatchRelay env nonce).mapEffects (fun row => .relay row.recipient row.request row.wireBytes)
  | .receivePartial header msg =>
    match s.checkChannel cfg env header with
    | .ok next => (next.storePartial cfg env header.peer msg).withoutEffects
    | .error refusal => refusal.withoutEffects
  | .proposeAssemble member => (s.propose cfg env member).withoutEffects
  | .handoffEffect id =>
    ((s.retirementPass env.preflight).handoff cfg env id).mapEffects (fun h => .handoff h.kind h.tx h.outcome)
  | .observeSettlement tx => (s.settle cfg env tx).withoutEffects
  | .prunePass => ⟨(s.retirementPass env.preflight).prune cfg env, .ok, []⟩
  | .recordAlert tx point script => (s.recordWatch cfg env tx point script).withoutEffects
  | .pending | .events _ | .health => ⟨s, .ok, []⟩

def pendingCommitments (entries : List α) (live : α → Bool) (commitId : α → Digest) : List Digest :=
  ((entries.filter live).map commitId).mergeSort (· ≤ ·)

def projectedBody (s : NodeState) (env : StepEnv) (reply : PublicReply) : Action → ObservationBody
  | .pending =>
    if s.poisoned then .reply (.error .integrity)
    else .pending (pendingCommitments s.pendingLog (fun p => env.nowEff ≤ p.expiry) (·.commitId))
  | .events since => .events (s.alerts.filter (fun a => since < a.seq)) s.alertCursor
  | .health => .health env.serving s.lockedDown s.lastDeadlineTick env.generationClaimed env.vaultWalletServing
  | _ => .reply reply

def commitLatches (s next : NodeState) (env : StepEnv) (action : Action) : NodeState :=
  let lockedDown := match action with
    | .poisonLatch => true
    | .deadlineTick => s.lockedDown || s.cutoff env.nowEff
    | _ => s.lockedDown
  let poisoned := match action with
    | .poisonLatch => true
    | _ => s.poisoned
  let inFlightTokens := action.finishedChannelTokens next
  { next with lockedDown, poisoned, inFlightTokens, armed := s.armed || next.armed }

def commitLedger (cfg : Config) (s : NodeState) (result : Transition Effect) : Transition Effect :=
  if result.state.ledger.limit = cfg.policy.hotMaxWindow then result else .refuse s .integrity

def stepWith (cfg : Config) (s : NodeState) (input : StepEnv) (action : Action)
    (advance : StepEnv → Transition Effect) : StepResult :=
  let env := input.effective s
  let early :=
    if action.linkRefused cfg.policy cfg.member.node env.link then some (0, .drop)
    else if action.channel && s.poisoned then
      match env.framing with
      | .invalidHeader => some (400, .refused .headerFraming)
      | .headerTimeout => some (408, .timeout)
      | _ => some (500, .refused .integrity)
    else if action.publicIngress then
      match env.framing with
      | .ready => none
      | .invalidHeader => some (400, .refused .headerFraming)
      | .headerTimeout => some (408, .timeout)
      | .invalid => some (400, .refused .malformed)
      | .oversized => if action.channel then some (400, .refused .channelOversized)
        else some (413, .refused .malformed)
      | .saturated => some (429, .refused .saturated)
      | .timeout => if action.channel then some (429, .rateLimited 1) else some (408, .timeout)
      | .drop => some (0, .drop)
    else none
  let result := match early with
    | some (_, reply) =>
      let state := match action with
        | .ingressSpend token _ => s.releaseToken token
        | _ => s
      (⟨state, reply, []⟩ : Transition Effect)
    | none => advance env
  let result := commitLedger cfg s result
  let reply := result.reply.publicView cfg.policy env action
  let status := match early, action with
    | some (status, _), _ => status
    | none, .pending => if s.poisoned then 500 else 200
    | none, _ => reply.status
  let state := commitLatches s (result.state.retainFailedRelay env result.effects) env action
  let body := projectedBody state env reply action
  ⟨state, result.effects, ⟨status, body, result.effects.filterMap Effect.publicView,
    env.sample, env.preflight.stamp, env.preflight.fresh, env.transport, env.framing⟩⟩

def step (cfg : Config) (s : NodeState) (input : StepEnv) (action : Action) : StepResult :=
  stepWith cfg s input action (fun env => run cfg s env action)

/-- Commit authenticated envelope freshness, replay, and quota before opening
    the inner body. The placeholder is PIN-less and never reaches ingress. -/
def stepChannelGuard (cfg : Config) (s : NodeState) (input : StepEnv) (header : ChannelHeader)
    (placeholder : RefreshRequest) (token : SpendToken) : StepResult :=
  stepWith cfg s input (.receiveRelay header (.refresh placeholder) token) fun env =>
    match s.checkChannel cfg env header with
    | .ok next => ⟨next, .ok, []⟩
    | .error refusal => refusal.withoutEffects

/-- Resume after the envelope guard has committed. Outer-stale continuation is
    receipt-only. Neither continuation enters the channel replay log twice. -/
def stepAdmittedRelay (cfg : Config) (s : NodeState) (input : StepEnv) (header : ChannelHeader)
    (req : Request) (token : SpendToken) (stale : Bool) : StepResult :=
  stepWith cfg s input (.receiveRelay header req token) fun env =>
    let admitted := if stale then .error (.refuse s .channelStale) else .ok s
    runRelay cfg env header req token admitted

def stepAdmittedPartial (cfg : Config) (s : NodeState) (input : StepEnv) (header : ChannelHeader)
    (msg : PartialMessage) : StepResult :=
  stepWith cfg s input (.receivePartial header msg) fun env =>
    (s.storePartial cfg env header.peer msg).withoutEffects

def stepBeginRefresh (cfg : Config) (s : NodeState) (input : StepEnv) (req : RefreshRequest)
    (owner : SpendToken) : StepResult :=
  stepWith cfg s input (.ingressRefresh req) fun env =>
    (s.beginRefresh cfg env owner req).mapEffects (fun r => .relay r.recipient r.request r.wireBytes)

def stepEndRefresh (cfg : Config) (s : NodeState) (input : StepEnv) (req : RefreshRequest)
    (owner : SpendToken) (subordinatedAtAdmission unwind : Bool) : StepResult :=
  stepWith cfg s input (.ingressRefresh req) fun env =>
    (s.endRefresh cfg env owner req subordinatedAtAdmission unwind).mapEffects (fun r =>
      .relay r.recipient r.request r.wireBytes)

def stepReleaseRelay (cfg : Config) (s : NodeState) (input : StepEnv) (row : RelayReservation)
    (handedOff : Bool) : StepResult :=
  stepWith cfg s input (.dispatchRelay row.nonce) fun _ =>
    ⟨s.releaseRelay row handedOff, .ok, []⟩

def stepMarkRelayed (cfg : Config) (s : NodeState) (input : StepEnv) (row : RelayReservation) : StepResult :=
  stepWith cfg s input (.dispatchRelay row.nonce) fun _ => ⟨s.markRelayed row, .ok, []⟩

end Node
end S25
