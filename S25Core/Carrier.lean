prelude
import S25Core.Ingress

namespace S25

def HolderIntent.alternate (i : HolderIntent) (peer : NodeId) : Option Alternate :=
  (i.alternates.find? (fun entry => entry.1 == peer)).map Prod.snd

def HolderIntent.recordAlternate (i : HolderIntent) (peer : NodeId) (value : Option Alternate) :
    HolderIntent :=
  let other := i.alternates.filter (fun entry => entry.1 != peer)
  { i with alternates := match value with | none => other | some a => (peer, a) :: other }

def SpendRequest.receipt (cfg : Config) (r : SpendRequest) (peer : NodeId) : CarrierReceipt :=
  ⟨r.auth.nonce, r.auth.expiry, cfg.crypto.signatureTag r.auth.coordSig, peer⟩

def NodeState.carrier (s : NodeState) (key : CarrierKey) : Option HolderIntent :=
  s.intents.find? (fun i => i.key == key && !i.retired && !i.committed)

def NodeState.carrierNonce (s : NodeState) (receipt : CarrierReceipt) (env : StepEnv) : Option NonceRecord :=
  s.nonceLog.find? (fun n => n.key == receipt.nonce && n.expiry == receipt.expiry &&
    n.monoDeadline.any (env.nowMono < ·))

inductive CarrierLookup where
  | quiet | busy | clock
  | exact (key : CarrierKey)
  | derive (key : CarrierKey)
  deriving DecidableEq, BEq, Repr

-- Lockdown refuses new authority at `acquire`. An ordinary receipt of a Carrier staged before it still
-- counts (NCH-29); only the outer-stale path stops there (NCH-37).
def NodeState.lookupCarrier (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (outerStale : Bool) : CarrierLookup := Id.run do
  if s.poisoned || receipt.peer == cfg.member.node ||
      !cfg.policy.members.any (fun m => m.node == receipt.peer) ||
      (outerStale && s.lockedDown) || (outerStale && s.coordHighWater ≥ receipt.expiry) then return .quiet
  let some nonce := s.carrierNonce receipt env | return .quiet
  let some i := s.intents.find? (fun i =>
    i.nonceKey == nonce.key && i.expiryWall == nonce.expiry && some i.deadlineMono == nonce.monoDeadline)
    | return if nonce.owner.isSome then .busy else .quiet
  if i.retired || i.committed || i.holders.contains receipt.peer then return .quiet
  let alternate := i.alternate receipt.peer
  if i.signatureTag == receipt.signatureTag || alternate == some (.resolved receipt.signatureTag) then
    if env.nowEff ≥ i.expiryWall then return .clock
    if i.ruling then return .busy
    if !i.relayReady then return .busy
    if !i.holders.contains cfg.member.node then return .quiet
    return .exact i.key
  if i.ruling then return .busy
  if !i.relayReady then return .busy
  match alternate with
  | none => return .derive i.key
  | some (.pending tag _) => return if tag == receipt.signatureTag then .busy else .quiet
  | some _ => return .quiet

def CarrierLookup.reply (v : CarrierLookup) (outerStale : Bool) : Reply :=
  match v with
  | .busy => .rateLimited 1
  | .clock => .rateLimited 30
  | .exact _ => if outerStale then .rateLimited 30 else .ok
  | _ => if outerStale then .refused .channelStale else .ok

def NodeState.confirmCarrier (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (key : CarrierKey) : Transition Empty :=
  let verdict := s.lookupCarrier cfg env receipt false
  if verdict != .exact key then ⟨s, verdict.reply false, []⟩
  else match s.countHolder cfg env receipt.peer key with
    | none => ⟨s, .ok, []⟩
    | some next => ⟨next, .ok, []⟩

def NodeState.finishCarrierReceipt (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (outerStale : Bool) (v : CarrierLookup) : Transition Empty :=
  match v with
  | .exact key =>
    if outerStale then ⟨s, .rateLimited 30, []⟩
    else s.confirmCarrier cfg (env.registrationSample s) receipt key
  | v => ⟨s, v.reply outerStale, []⟩

def NodeState.startAlternate (cfg : Config) (s : NodeState) (receipt : CarrierReceipt)
    (key : CarrierKey) (owner : SpendToken) (req : SpendRequest) (outerStale : Bool) :
    Transition Empty := Id.run do
  if s.alternateWork.isSome then return ⟨s, .rateLimited 1, []⟩
  let some i := s.carrier key | return ⟨s, CarrierLookup.quiet.reply outerStale, []⟩
  if (i.alternate receipt.peer).isSome then return ⟨s, .rateLimited 1, []⟩
  let marker := cfg.crypto.claimTag receipt.signatureTag
  let invocation := s.alternateInvocation + 1
  let claim : AlternateClaim := ⟨key, receipt, marker, owner, outerStale, invocation⟩
  let marked := s.putIntent (i.recordAlternate receipt.peer (some (.pending receipt.signatureTag marker)))
  return ⟨{ marked with alternateWork := some ⟨claim, req⟩, alternateInvocation := invocation },
    .rateLimited 1, []⟩

/-- A finished derivation records its result, also when its receipt can no longer count: a pending mark left
behind would refuse this sender until `D` (`NCH-39`, `NCH-42`). At `D` nothing changes (`NCH-35`). -/
def NodeState.completeAlternate (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) : Transition Empty := Id.run do
  let some work := s.alternateWork | return ⟨s, .ok, []⟩
  if work.claim != claim then return ⟨s, .ok, []⟩
  let released := { s with alternateWork := none }
  let quiet := (⟨released, CarrierLookup.quiet.reply claim.outerStale, []⟩ : Transition Empty)
  let some i := released.carrier claim.key | return quiet
  let r := claim.receipt
  if i.alternate r.peer != some (.pending r.signatureTag claim.marker) then return quiet
  if unwind then
    return ⟨released.putIntent (i.recordAlternate r.peer none), .rateLimited 1, []⟩
  if (released.carrierNonce r env).isNone then return quiet
  let result := if cfg.crypto.carrierHash work.request == i.carrierHash then Alternate.resolved r.signatureTag else .spent
  let next := released.putIntent (i.recordAlternate r.peer (some result))
  return next.finishCarrierReceipt cfg env r claim.outerStale (next.lookupCarrier cfg env r claim.outerStale)

def NodeState.resolveCarrier (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (outerStale : Bool) : Transition Empty :=
  let r := req.receipt cfg peer
  match s.lookupCarrier cfg env r outerStale with
  | .derive key => s.startAlternate cfg r key token req outerStale
  | v => s.finishCarrierReceipt cfg env r outerStale v

def SpendRequest.receiptOk (cfg : Config) (r : SpendRequest) : Bool :=
  cfg.crypto.checkCoordinator cfg.policy.wallet (.spend r) &&
    r.auth.revision == 5 && r.auth.policyVersion == cfg.policy.policyVersion &&
    !r.auth.nonce.isEmpty && r.auth.nonce.length ≤ 64 && (Request.spend r).fits cfg

-- Relay observations acknowledge decodable local ingress outcomes (NCH-27).
def NodeState.relaySpend (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (ingress : NodeState → Transition RelayDelivery) :
    Transition RelayDelivery := Id.run do
  if token.surface != .channel then return .refuse s .saturated
  if s.nonceLog.any (fun n => n.key == req.auth.nonce && n.live env) then
    if req.receiptOk cfg then return ((s.releaseToken token).resolveCarrier cfg env peer req token false).withoutEffects
    else return ⟨s.releaseToken token, .ok, []⟩
  let acquired := if s.inFlightTokens.contains token then ⟨s, .ok, []⟩ else s.acquire cfg token
  if acquired.reply != .ok then return acquired.withoutEffects
  let owned := ingress acquired.state
  let receipt := owned.state.resolveCarrier cfg (env.effective owned.state) peer req token false
  return ⟨receipt.state, receipt.reply, owned.effects⟩

def NodeState.receiveRelay (cfg : Config) (s : NodeState) (env : StepEnv)
    (peer : NodeId) (req : Request) (token : SpendToken) : Transition RelayDelivery :=
  match req with
  | .refresh r => { s.ingressRefresh cfg env r with reply := .ok }
  | .spend r => s.relaySpend cfg env peer r token (fun t => t.ingressSpend cfg env token r)

def NodeState.staleRelay (cfg : Config) (s : NodeState) (env : StepEnv) (header : ChannelHeader)
    (req : Request) (token : SpendToken) : Transition Empty :=
  match req with
  | .spend r =>
    if header.knownType && header.payloadOk && token.surface == .channel && r.receiptOk cfg then
      s.resolveCarrier cfg env header.peer r token true
    else .refuse s .channelStale
  | .refresh _ => .refuse s .channelStale

end S25
