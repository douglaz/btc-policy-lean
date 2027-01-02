prelude
import S25Core.Ledger
import Init.Data.Int.Repr

namespace S25

structure Clocks where
  rawWall : Nat
  nowEff : Nat
  nowMono : Nat
  chanHighWater : Nat
  deriving DecidableEq, BEq, Repr

inductive Surface where
  | sign | channel
  deriving DecidableEq, BEq, Repr

/-- Spend owners per surface: two `/sign` permits and the configured `/channel` permits. -/
def Surface.permitLimit (channelPermits : Nat) : Surface → Nat
  | .sign => 2
  | .channel => channelPermits

/-- The runtime's two critical locks. -/
inductive LockRank where
  | sign | store
  deriving DecidableEq, BEq, Repr

/-- The store can be entered on its own or while holding the sign lock, never the reverse. -/
def LockRank.canEnter : Option LockRank → LockRank → Bool
  | none, _ | some .sign, .store => true
  | _, _ => false

structure SpendToken where
  surface : Surface
  permit : Nat
  generation : Nat
  deriving DecidableEq, BEq, Repr

structure Share where
  inputIdx : Nat
  signingMessage : Digest
  signer : Digest
  signature : Signature
  deriving DecidableEq, BEq, Repr

structure Candidate where
  gen : Nat
  checked : CheckedTx
  pairSibling : Option Digest
  opened : Bool
  fireAt : Nat
  reservedAt : Nat
  withheldShare : List Share
  partials : List Share := []
  terminal : Bool := false
  wasBroadcast : Bool := false
  deriving DecidableEq, BEq, Repr

def Candidate.role (c : Candidate) : Role := c.checked.txClass
def Candidate.id (c : Candidate) : Digest := c.checked.commitId

structure SelectedSlot where
  escapeId : Digest
  spendId : Digest
  duress : Bool
  windowClose : Nat
  deriving DecidableEq, BEq, Repr

structure PendingEntry where
  commitId : Digest
  hotTxid : Digest
  escapeId : Digest
  escapeTxid : Digest
  inputs : List Outpoint
  expiry : Nat
  deriving DecidableEq, BEq, Repr

structure CarrierKey where
  nonce : Nonce
  expiry : Nat
  deadline : Nat
  signatureTag : Digest
  carrierHash : Digest
  deriving DecidableEq, BEq, Repr

structure CarrierReceipt where
  nonce : Nonce
  expiry : Nat
  signatureTag : Digest
  peer : NodeId
  deriving DecidableEq, BEq, Repr

inductive Alternate where
  | pending (tag marker : Digest)
  | resolved (tag : Digest)
  | spent
  deriving DecidableEq, BEq, Repr

structure AlternateClaim where
  key : CarrierKey
  receipt : CarrierReceipt
  marker : Digest
  owner : SpendToken
  outerStale : Bool
  invocation : Nat
  deriving DecidableEq, BEq, Repr

structure AlternateWork where
  claim : AlternateClaim
  -- The active worker holds the body only until it completes or unwinds.
  -- This field is never copied into a Carrier memo or a nonce tombstone.
  request : SpendRequest
  deriving DecidableEq, BEq, Repr

structure HolderIntent where
  nonceKey : Nonce
  carrierHash : Digest
  spendCommitId : Option Digest
  boundPair : Option (Digest × Digest)
  localAccepted : Bool
  localDuress : Bool
  firstSeen : Nat
  expiryWall : Nat
  deadlineMono : Nat
  holders : List NodeId
  committed : Bool := false
  retired : Bool := false
  ruling : Bool := false
  signatureTag : Digest := 0
  alternates : List (NodeId × Alternate) := []
  relayReady : Bool := true
  deriving DecidableEq, BEq, Repr

def HolderIntent.key (i : HolderIntent) : CarrierKey :=
  ⟨i.nonceKey, i.expiryWall, i.deadlineMono, i.signatureTag, i.carrierHash⟩

def HolderIntent.retire (i : HolderIntent) : HolderIntent :=
  { i with
    retired := true, ruling := false, signatureTag := 0, carrierHash := 0, alternates := []
    relayReady := false }

structure NonceRecord where
  key : Nonce
  expiry : Nat
  monoDeadline : Option Nat
  owner : Option SpendToken := none
  relayBytes : Nat := 0
  deriving DecidableEq, BEq, Repr

inductive SignCode where
  | WRONG_DESCRIPTOR | UNKNOWN_INPUT | DEST_NOT_ALLOWED | CHANGE_NOT_DERIVABLE
  | FEE_EXCEEDS_CAP | BAD_SIGHASH | USER_SIG_INVALID | COMMITMENT_EXPIRED
  | PSBT_INCONSISTENT | BAD_PIN | FRAUD_SUSPECTED | COORD_AUTH_INVALID
  | NONCE_REPLAYED | COORD_NONCE_CAPACITY | CANDIDATE_CAPACITY | EXPIRY_TOO_SHORT
  | REFRESH_TOO_SOON | REFRESH_FEE_EXCEEDS_CAP | REFRESH_SUBORDINATED
  | HOT_BUDGET_EXCEEDED | HOT_VELOCITY_EXCEEDED | HISTORY_CAPACITY
  deriving DecidableEq, BEq, Repr

inductive FaultTx where
  | spend | escape | refresh
  deriving DecidableEq, BEq, Repr

inductive FaultEntry where
  | input (index : Nat) (code : SignCode)
  | output (index : Nat) (code : SignCode)
  deriving DecidableEq, BEq, Repr

structure Faults where
  tx : FaultTx
  entries : List FaultEntry
  truncated : Bool
  deriving DecidableEq, BEq, Repr

structure SignRefusal where
  code : SignCode
  check : String
  detail : String
  faults : Option Faults := none
  deriving DecidableEq, BEq, Repr

inductive Reply where
  | ok
  | accepted (principal : Digest) (escape : Option Digest) (fireAt firstSeen : Nat)
  | refused (reason : Refusal) (escape : Bool := false)
  | decodedRefusal (value : SignRefusal)
  | rateLimited (seconds : Nat)
  | timeout | drop
  deriving DecidableEq, BEq, Repr

structure ReplayKey where
  principal : RawMember
  escape : Option RawMember
  expiry : Nat
  deriving DecidableEq, BEq, Repr

structure ReplayRecord where
  key : ReplayKey
  pair : Option (Digest × Digest)
  reply : Reply
  deriving DecidableEq, BEq, Repr

structure EscapeEnvelope where
  version : Nat
  locktime : Nat
  inputs : List Input
  scripts : List Bytes
  deriving DecidableEq, BEq, Repr

structure RetirementCertificate where
  member : Digest
  spender : Digest
  anchor : Digest
  tip : Digest
  height : Nat
  tipHeight : Nat
  stamp : Nat
  linked : Bool
  deriving DecidableEq, BEq, Repr

structure HistoryFootprint where
  records : Nat := 0
  bytes : Nat := 0
  references : Nat := 0
  variants : Nat := 0
  edges : Nat := 0
  selections : Nat := 0
  deriving DecidableEq, BEq, Repr

def HistoryFootprint.add (a b : HistoryFootprint) : HistoryFootprint :=
  ⟨a.records + b.records, a.bytes + b.bytes, a.references + b.references,
    a.variants + b.variants, a.edges + b.edges, a.selections + b.selections⟩

structure RetainedHistory where
  accepted : List CheckedTx := []
  evaluated : List ReplayKey := []
  charged : HistoryFootprint := {}
  cohorts : List (Digest × List Digest) := []
  retiredEnvelopes : List EscapeEnvelope := []
  retirementCertificates : List RetirementCertificate := []
  certificateFault : Bool := false
  deriving DecidableEq, BEq, Repr

structure PartialRow where
  gen : Nat
  member : CheckedTx
  share : Share
  originalDeadline : Nat
  sender : NodeId
  deriving DecidableEq, BEq, Repr

structure PartialMessage where
  wallet : Digest
  member : Digest
  txid : Digest
  userSigHash : Digest
  sighashAll : Bool := true
  inputIdx : Nat
  signer : NodeId
  signature : Signature
  deriving DecidableEq, BEq, Repr

structure QueueEntry where
  id : Nat
  recipient : NodeId
  row : PartialRow
  deriving DecidableEq, BEq, Repr

inductive Delivery where
  | sent | retry | dropped
  deriving DecidableEq, BEq, Repr

structure Finalized where
  member : CheckedTx
  userWitnesses : List Signature
  witnesses : List (List Share)
  deriving DecidableEq, BEq, Repr

structure FinalEvidence where
  view : Nat
  exact : Finalized
  /-- The exact vsize of the witnessed bytes. The model serializes nothing, so it is an input. -/
  size : Nat
  verifiedWitness : Bool
  /-- The backend's mempool accepts these bytes on their own (`WTC-26`). -/
  standaloneAccepted : Bool
  /-- It refuses them for their fee, and for nothing else. -/
  belowFloor : Bool
  spendableEscapeOutput : Bool
  deriving DecidableEq, BEq, Repr

/-- One escape-operator session on one connection. `wallet`, `recipient` and `parent` are what its
proof names, and `link` is the connection the proof ran on and the export is written to. -/
structure OperatorSession where
  wallet : Digest
  recipient : Nat
  parent : Digest
  link : Link
  authenticated : Bool
  authorized : Bool
  deriving DecidableEq, BEq, Repr

inductive Handoff where
  | broadcast
  | exportParent (recipient : Nat)
  deriving DecidableEq, BEq, Repr

inductive BackendResult where
  | broadcast | refused | unknown
  deriving DecidableEq, BEq, Repr

structure Proposal where
  id : Nat
  gen : Nat
  evidence : FinalEvidence
  deriving DecidableEq, BEq, Repr

def Request.auth : Request → AuthFields
  | .spend r => r.auth
  | .refresh r => r.auth

def Request.padLength (r : Request) : Nat :=
  r.auth.shapeBytes + match r with
  | .spend _ => 912
  | .refresh _ => 528

structure RelayReservation where
  nonce : Nonce
  request : Request
  recipients : List NodeId
  wireBytes : Nat
  deadline : Nat
  deriving DecidableEq, BEq, Repr

/-- The count distinguishes attempts at one exact effect. Only retries can
    precede its terminal outcome. -/
structure PartialAttempts where
  effectId : Nat
  gen : Nat
  count : Nat
  outcome : Delivery
  deriving DecidableEq, BEq, Repr

structure EffectJournal where
  rows : List PartialRow := []
  queue : List QueueEntry := []
  partialAttempts : List PartialAttempts := []
  completedPartials : List QueueEntry := []
  proposals : List Proposal := []
  handoffs : List (Nat × Handoff) := []
  results : List (Nat × BackendResult) := []
  /-- Effect ids of the live proposals whose exact transaction was checked present. -/
  settlements : List Nat := []
  cursor : Nat := 0
  relays : List RelayReservation := []
  integrityFault : Bool := false
  deriving DecidableEq, BEq, Repr

/-- `STO-16` charges the payloads themselves, without their envelopes. -/
def EffectJournal.queueBytes (j : EffectJournal) : Nat :=
  let relay := (j.relays.map (fun r => r.request.padLength + 128 * r.recipients.length)).sum
  let payloads := j.rows.filter (fun row => j.queue.any (fun q => q.row == row))
  relay + 562 * payloads.length + 128 * j.queue.length

structure PeerDiag where
  count : Nat := 0
  water : Option Nat := none
  deriving DecidableEq, BEq, Repr

inductive Alert where
  | watch (txid : Digest) (point : Outpoint) (script : Bytes) (recovery : Bool)
  | stale (peer : NodeId) (water count : Nat) (skew : Int)
  deriving DecidableEq, BEq, Repr

structure AlertEntry where
  seq : Nat
  event : Alert
  deriving DecidableEq, BEq, Repr

structure NodeState where
  lockedDown : Bool := false
  poisoned : Bool := false
  armed : Bool := false
  overlayDeadline : Nat := 0
  selectedSlots : List SelectedSlot := []
  ratchet : Nat := 0
  coordHighWater : Nat := 0
  chanHighWater : Nat := 0
  candidates : List Candidate := []
  ledger : HotLedger := HotLedger.empty 0
  pendingLog : List PendingEntry := []
  replayKeys : List ReplayRecord := []
  retainedHistory : RetainedHistory := {}
  effectJournal : EffectJournal := {}
  intents : List HolderIntent := []
  nonceLog : List NonceRecord := []
  alternateWork : Option AlternateWork := none
  alternateInvocation : Nat := 0
  channelReplay : List (NodeId × Nonce × Nat) := []
  inFlightTokens : List SpendToken := []
  peerDiagState : List (NodeId × PeerDiag) := []
  alerts : List AlertEntry := []
  alertCursor : Nat := 0
  lastDeadlineTick : Option Nat := none
  generation : Nat := 0
  deriving DecidableEq, BEq, Repr

def NodeState.reservedRelayBytes (s : NodeState) : Nat :=
  (s.nonceLog.map NonceRecord.relayBytes).sum

structure PreWitnessEvidence where
  gen : Nat
  member : CheckedTx
  stamp : Nat
  deriving DecidableEq, BEq, Repr

structure ChainView where
  stamp : Nat := 0
  fresh : Bool := false
  /-- The coins this read grounds. For a Refresh they come from the chain without the mempool, so an
  input that a resident already spends is still here (`SPN-43`, `WTC-24`). -/
  prevouts : List Coin := []
  /-- The inputs the read with the mempool reports as absent or, for a Spend, unconfirmed. `SPN-25`
  tolerates them in a Spend; in a Refresh any of them asks for the replacement test. -/
  unconfirmedClaims : List Outpoint := []
  watched : List InputFact := []
  tipMtp : Option Nat := none
  /-- The one mempool transaction that spends all of those inputs of a Refresh. -/
  allowedReplacement : Option Digest := none
  activeAuthorized : List Digest := []
  retirementCertificates : List RetirementCertificate := []
  removedAnchors : List Digest := []
  /-- The backend's standalone relay requirement, in whole sat/kvB (`WTC-15`). -/
  standaloneRate : Option Nat := none
  packageChecked : Bool := false
  preWitness : Option PreWitnessEvidence := none
  finalEvidence : Option FinalEvidence := none
  operator : Option OperatorSession := none
  result : BackendResult := .unknown
  deriving DecidableEq, BEq, Repr

def ChainView.confirmedAge (view : ChainView) (age : Nat) (point : Outpoint) : Bool :=
  (do
    let tip ← view.tipMtp
    let coin ← view.prevouts.find? (fun (coin : Coin) => coin.fact.point == point)
    let mtp ← coin.confirmingMtp
    some (decide (mtp ≤ tip ∧ age ≤ tip - mtp))).getD false

inductive Framing where
  | ready | invalidHeader | headerTimeout | invalid | oversized | timeout | saturated | drop
  deriving DecidableEq, BEq, Repr

structure StepEnv where
  rawWall : Nat
  nowEff : Nat
  nowMono : Nat
  chanHighWater : Nat
  framing : Framing := .ready
  preflight : ChainView := {}
  registration : Option Clocks := none
  pinBudgetOk : Bool := true
  /-- What gate 13 decided under the commit hold. None when the node was locked down there, or had no such hold. -/
  committed : Option (Option Refusal) := none
  transport : Delivery := .sent
  link : Link := .loopback
  relayWorkerOwnsRows : Bool := false
  serving : Bool := true
  generationClaimed : Bool := true
  vaultWalletServing : Bool := true
  deriving DecidableEq, BEq, Repr

def StepEnv.sample (e : StepEnv) : Clocks := ⟨e.rawWall, e.nowEff, e.nowMono, e.chanHighWater⟩

def StepEnv.effective (e : StepEnv) (s : NodeState) : StepEnv :=
  { e with nowEff := max s.coordHighWater e.rawWall, chanHighWater := max s.chanHighWater e.chanHighWater }

structure VerifiedTx where
  tx : UnsignedTx
  stamp : Nat
  present : Bool
  recovery : Bool := false
  deriving DecidableEq, BEq, Repr

structure ChannelHeader where
  peer : NodeId
  authOk : Bool
  revision : Nat := 5
  nonce : Nonce
  sentAt : Nat
  walletOk : Bool := true
  manifestOk : Bool := true
  recipientOk : Bool := true
  canonical : Bool := true
  knownType : Bool := true
  payloadOk : Bool := true
  quotaRetry : Option Nat := none
  deriving DecidableEq, BEq, Repr

inductive PartialMode where
  | localWitness | publicTransport (recipient : NodeId)
  deriving DecidableEq, BEq, Repr

inductive RulingPhase where
  | begin | finish | unwind
  deriving DecidableEq, BEq, Repr

inductive Action where
  | acquireSpendToken (token : SpendToken)
  | releaseSpendToken (token : SpendToken)
  | ingressSpend (token : SpendToken) (req : SpendRequest)
  | ingressRefresh (req : RefreshRequest)
  | rulingSpend (token : SpendToken) (req : SpendRequest) (phase : RulingPhase)
  | completeAlternate (claim : AlternateClaim) (unwind : Bool)
  | receiveRelay (header : ChannelHeader) (request : Request) (token : SpendToken)
  | deadlineTick
  | poisonLatch
  | authorizePartial (member : Digest) (mode : PartialMode)
  | dispatchPartial (effectId : Nat)
  | dispatchRelay (nonce : Nonce)
  | receivePartial (header : ChannelHeader) (msg : PartialMessage)
  | proposeAssemble (member : Digest)
  | handoffEffect (effectId : Nat)
  | observeSettlement (tx : VerifiedTx)
  | prunePass
  | recordAlert (observed : VerifiedTx) (point : Outpoint) (script : Bytes)
  | pending | events (since : Nat) | health
  deriving DecidableEq, BEq, Repr

inductive Effect where
  | relay (recipient : NodeId) (request : Request) (wireBytes : Nat)
  | authority (row : PartialRow)
  | wirePartial (recipient : NodeId) (message : PartialMessage) (outcome : Delivery)
  | handoff (kind : Handoff) (tx : Finalized) (outcome : BackendResult)
  deriving DecidableEq, BEq, Repr

inductive PublicEffect where
  | relay (recipient : NodeId) (wireBytes : Nat)
  | partialDelivery (recipient : NodeId) (wireBytes : Nat) (outcome : Delivery)
  | broadcast (txid : Digest) (outcome : BackendResult)
  | exportParent (recipient : Nat) (txid : Digest) (outcome : BackendResult)
  deriving DecidableEq, BEq, Repr

inductive ChannelRejection where
  | MALFORMED_JSON | OVERSIZED_BODY | BAD_PROTOCOL_VERSION | WRONG_WALLET | WRONG_MANIFEST
  | WRONG_RECIPIENT | UNKNOWN_SENDER | BAD_CHANNEL_SIG | STALE_TIMESTAMP | REPLAYED_NONCE
  | MALFORMED_PAYLOAD | UNKNOWN_MSG_TYPE | PAYLOAD_WALLET_MISMATCH | SIGNER_MISMATCH
  | WRONG_SIGHASH_TYPE | WRONG_TXID | WRONG_USER_SIG_HASH | WRONG_INPUT | BAD_PARTIAL_SIG
  deriving DecidableEq, BEq, Repr

inductive PublicReply where
  | ok
  | accepted (principal : Digest) (escape : Option Digest) (fireAt firstSeen : Nat)
  | refused (value : SignRefusal)
  | rejected (reason : ChannelRejection)
  | unknownCandidate
  | rateLimited (retryAfterSecs : Nat)
  | error (reason : Refusal) (detail : Option String := none)
  | timeout | drop
  deriving DecidableEq, BEq, Repr

inductive ObservationBody where
  | reply (value : PublicReply)
  | pending (members : List Digest)
  | events (entries : List AlertEntry) (cursor : Nat)
  | health (serving lockedDown : Bool) (tick : Option Nat) (generationClaimed walletServing : Bool)
  deriving DecidableEq, BEq, Repr

structure PublicObs where
  status : Nat
  body : ObservationBody
  effects : List PublicEffect
  clocks : Clocks
  preflightStamp : Nat
  preflightFresh : Bool
  transport : Delivery
  framing : Framing
  deriving DecidableEq, BEq, Repr

structure RelayDelivery where
  recipient : NodeId
  request : Request
  wireBytes : Nat

structure PartialDelivery where
  recipient : NodeId
  message : PartialMessage
  outcome : Delivery

structure BackendHandoff where
  kind : Handoff
  tx : Finalized
  outcome : BackendResult

structure Transition (α : Type := Effect) where
  state : NodeState
  reply : Reply := .ok
  effects : List α := []
  deriving DecidableEq, BEq, Repr

def Transition.mapEffects (t : Transition α) (emit : α → Effect) : Transition Effect :=
  ⟨t.state, t.reply, t.effects.map emit⟩

def Transition.withoutEffects (t : Transition Empty) : Transition β :=
  ⟨t.state, t.reply, []⟩

structure StepResult where
  state : NodeState
  effects : List Effect
  obs : PublicObs
  deriving DecidableEq, BEq, Repr

def Candidate.find (s : NodeState) (id : Digest) : Option Candidate :=
  s.candidates.find? (fun c => c.id == id)

def NodeState.hotLedger (s : NodeState) : List Reservation := s.ledger.rows

def NodeState.subordinated (s : NodeState) (now : Nat) : Bool :=
  s.pendingLog.any (fun p => now ≤ p.expiry) || !s.inFlightTokens.isEmpty

def NodeState.refusesSigning (s : NodeState) : Bool := s.lockedDown || s.poisoned

def NodeState.cutoff (s : NodeState) (now : Nat) : Bool :=
  s.armed && max s.ratchet now ≥ s.overlayDeadline

end S25
