prelude
import S25Core.State
import Init.Data.String.Basic

namespace S25

def Refusal.signCodeCheck : Refusal → SignCode × String
  | .lockdown => (.FRAUD_SUSPECTED, "lockdown")
  | .coordinator => (.COORD_AUTH_INVALID, "coord_sig")
  | .nonceShape => (.COORD_AUTH_INVALID, "coord_nonce")
  | .version | .protocolVersion => (.PSBT_INCONSISTENT, "policy_version")
  | .nonceReplay => (.NONCE_REPLAYED, "coord_nonce")
  | .nonceCapacity => (.COORD_NONCE_CAPACITY, "coord_nonce_capacity")
  | .storeCapacity => (.HISTORY_CAPACITY, "retained_history_capacity")
  | .outboxCapacity => (.HISTORY_CAPACITY, "relay_outbox_capacity")
  | .expiry => (.COMMITMENT_EXPIRED, "commitment_expiry")
  | .horizon => (.EXPIRY_TOO_SHORT, "delivery_horizon")
  | .schedule => (.EXPIRY_TOO_SHORT, "commitment_expiry")
  | .pin => (.BAD_PIN, "pin")
  | .pinBudget => (.BAD_PIN, "pin_attempt_budget")
  | .userSignature => (.USER_SIG_INVALID, "user_signature")
  | .sighash => (.BAD_SIGHASH, "user_signature")
  | .preflight => (.PSBT_INCONSISTENT, "prevout_ground_truth")
  | .unknownInput => (.UNKNOWN_INPUT, "input_ownership")
  | .prevout => (.PSBT_INCONSISTENT, "prevout_ground_truth")
  | .replacement => (.UNKNOWN_INPUT, "replacement_inputs")
  | .destination => (.DEST_NOT_ALLOWED, "destination_allowlist")
  | .fee => (.FEE_EXCEEDS_CAP, "fee_cap")
  | .txClass => (.PSBT_INCONSISTENT, "transaction_class")
  | .escapeCoverage => (.PSBT_INCONSISTENT, "transaction_class")
  | .hotBudget => (.HOT_BUDGET_EXCEEDED, "hot_budget")
  | .hotVelocity => (.HOT_VELOCITY_EXCEEDED, "hot_budget_velocity")
  | .candidateCapacity => (.CANDIDATE_CAPACITY, "candidate_registry_capacity")
  | .identity => (.PSBT_INCONSISTENT, "candidate_identity")
  | .signing => (.PSBT_INCONSISTENT, "signing")
  | .refreshTooSoon => (.REFRESH_TOO_SOON, "refresh_min_interval")
  | .refreshRate => (.REFRESH_FEE_EXCEEDS_CAP, "refresh_fee_cap")
  | .refreshSubordinated => (.REFRESH_SUBORDINATED, "refresh_subordination")
  | _ => (.PSBT_INCONSISTENT, "psbt_consistency")

def Refusal.signDetail : Refusal → String
  | .lockdown => "funds quarantined by policy"
  | .pinBudget => "PIN attempt budget exhausted"
  | .identity => "commitment belongs to a resident pair"
  | .storeCapacity => "retained history reservation unavailable"
  | .outboxCapacity => "relay outbox reservation unavailable"
  | _ => "validation failed"

def FaultEntry.code : FaultEntry → SignCode
  | .input _ code | .output _ code => code

def Faults.collect (tx : FaultTx) (items : List α) (fault : Nat → α → Option FaultEntry) :
    Option Faults := Id.run do
  let mut index := 0
  let mut count := 0
  let mut entries := []
  for item in items do
    if let some entry := fault index item then
      if count == 32 then return some ⟨tx, entries.reverse, true⟩
      entries := entry :: entries
      count := count + 1
    index := index + 1
  return if count == 0 then none else some ⟨tx, entries.reverse, false⟩

def RawMember.faults (m : RawMember) (policy : Policy) (view : ChainView) (tx : FaultTx)
    (reason : Refusal) : Option Faults :=
  let coin := fun point => view.prevouts.find? (fun c => c.fact.point == point)
  let inputs := fun code fails => Faults.collect tx m.facts (fun idx fact =>
    if fails fact then some (.input idx code) else none)
  match reason with
  | .missingWitness => Faults.collect tx m.tx.inputs (fun idx _ =>
      if m.missingWitness.contains idx then some (.input idx .PSBT_INCONSISTENT) else none)
  | .unknownInput => inputs .UNKNOWN_INPUT (fun f => !policy.vaultScripts.contains (f.script, f.witnessScript))
  | .prevout => Faults.collect tx m.facts (fun idx fact =>
      if m.prevoutMismatch view.prevouts idx fact then some (.input idx .PSBT_INCONSISTENT) else none)
  | .replacement => inputs .UNKNOWN_INPUT (fun f =>
      if tx == .refresh then view.unconfirmedClaims.contains f.point || (coin f.point).isNone
      else (coin f.point).isNone && !view.unconfirmedClaims.contains f.point)
  | .refreshTooSoon => inputs .REFRESH_TOO_SOON (fun f => !(view.confirmedAge policy.refreshAge f.point))
  | .destination => Faults.collect tx m.tx.outputs (fun idx o =>
      if !policy.vault o && !policy.escape o && !policy.hotScripts.contains o.script then
        some (.output idx (if m.changeHints.contains idx then .CHANGE_NOT_DERIVABLE else .DEST_NOT_ALLOWED))
      else none)
  | _ => none

def Refusal.signView (reason : Refusal) (escape : Bool := false) (faults : Option Faults := none) :
    SignRefusal :=
  let (code, check) := reason.signCodeCheck
  let code := ((faults.bind fun f => f.entries.head?).map FaultEntry.code).getD code
  let check := if code == .CHANGE_NOT_DERIVABLE then "verified_change" else check
  ⟨code, if escape then "escape:" ++ check else check, reason.signDetail, faults⟩

def Refusal.channelView : Refusal → PublicReply
  | .headerFraming => .error .headerFraming
  | .malformed => .rejected .MALFORMED_JSON
  | .channelOversized => .rejected .OVERSIZED_BODY
  | .protocolVersion => .rejected .BAD_PROTOCOL_VERSION
  | .channelWallet => .rejected .WRONG_WALLET
  | .channelManifest => .rejected .WRONG_MANIFEST
  | .channelRecipient => .rejected .WRONG_RECIPIENT
  | .channelSender => .rejected .UNKNOWN_SENDER
  | .channelAuth => .rejected .BAD_CHANNEL_SIG
  | .channelStale => .rejected .STALE_TIMESTAMP
  | .channelReplay => .rejected .REPLAYED_NONCE
  | .channelPayload => .rejected .MALFORMED_PAYLOAD
  | .channelType => .rejected .UNKNOWN_MSG_TYPE
  | .wallet => .rejected .PAYLOAD_WALLET_MISMATCH
  | .signer => .rejected .SIGNER_MISMATCH
  | .sighash => .rejected .WRONG_SIGHASH_TYPE
  | .txid => .rejected .WRONG_TXID
  | .witnessHash => .rejected .WRONG_USER_SIG_HASH
  | .inputIndex => .rejected .WRONG_INPUT
  | .partialSignature => .rejected .BAD_PARTIAL_SIG
  | .unknownCandidate => .unknownCandidate
  | .saturated => .rateLimited 1
  | .integrity => .error .integrity (some "channel task failed unexpectedly")
  | _ => .ok

def Refusal.signError : Refusal → Option PublicReply
  | .headerFraming => some (.error .headerFraming)
  | .saturated => some (.error .saturated (some "sign capacity exhausted"))
  | .messageFit => some (.error .messageFit (some "request exceeds max_msg_bytes"))
  | .malformed => some (.error .malformed (some "malformed request"))
  | _ => none

def Reply.publicView (policy : Policy) (env : StepEnv) (action : Action) : Reply → PublicReply
  | .ok => .ok
  | .timeout => .timeout
  | .drop => .drop
  | .rateLimited seconds => .rateLimited seconds
  | .accepted principal escape fireAt firstSeen => .accepted principal escape fireAt firstSeen
  | .decodedRefusal value => .refused value
  | .refused reason escape => match action with
    | .receiveRelay .. | .receivePartial .. | .completeAlternate .. => reason.channelView
    | .ingressSpend _ req | .rulingSpend _ req _ =>
      if let some error := reason.signError then error else
      let (member, tx) := if escape then (req.escape, FaultTx.escape) else (req.hot, .spend)
      .refused (reason.signView escape (member.faults policy env.preflight tx reason))
    | .ingressRefresh req =>
      if let some error := reason.signError then error else
      .refused (reason.signView false (req.refresh.faults policy env.preflight .refresh reason))
    | _ => .error reason

def PublicReply.status : PublicReply → Nat
  | .timeout => 408
  | .drop => 0
  | .rejected _ | .error .malformed _ | .error .headerFraming _ | .error .messageFit _ => 400
  | .rateLimited _ | .error .saturated _ => 429
  | .unknownCandidate => 409
  | .error .integrity _ => 500
  | _ => 200

end S25
