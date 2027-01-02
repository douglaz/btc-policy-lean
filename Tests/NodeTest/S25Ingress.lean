import Node.S25.Runtime
import Verifier.CoreTransaction

namespace Tests.NodeTest.S25Ingress

open Lean Node Verifier

def check (passed : Bool) (message : String) : IO Unit :=
  unless passed do throw (IO.userError message)

def scalar (n : UInt8) : IO Secret.Key := do
  let .ok key ← Secret.loadKey ⟨Array.replicate 31 0 |>.push n⟩ | throw (IO.userError "fixture key")
  return key

def publicKey (n : UInt8) : IO ByteArray := do
  let some publicKey ← Secret.publicKey (← scalar n) | throw (IO.userError "fixture public key")
  return publicKey

def fixture (dir : System.FilePath) (limits : S25.Limits := {}) (fail := false)
    (readPreflight : IO Unit := pure ()) (sendRelay : IO Unit := pure ())
    (source : Option Clock.Source := none) (memberZero : S25.Digest := 7) (holdMs := 300)
    (peerAnswer : IO Unit := pure ()) (persist : BaseIO Bool := pure true) : IO S25Ingress.Service := do
  let user ← publicKey 1
  let coordinator ← publicKey 8
  let peer ← publicKey 13
  let own ← publicKey 12
  let signer ← publicKey 14
  let wallet := ByteArray.mk (Array.replicate 32 0x77)
  let manifest := ByteArray.mk (Array.replicate 32 0x88)
  let policy : S25.Policy := {
    wallet := Encoding.bigValue wallet, policyVersion := 2
    members := [⟨0, memberZero⟩, ⟨1, Encoding.bigValue own⟩, ⟨2, Encoding.bigValue signer⟩]
    threshold := 2
    vaultScripts := [([0x51], [0x51])], hotScripts := [[0x52]], escapeScripts := [[0x53]]
    hold := 40, slack := 10, duressDelay := 100, epsilon := 1, deliveryHorizon := 5
    maxAge := 300, hotWindow := 400, hotMaxTx := 8500, hotMaxWindow := 17000
    refreshAge := 30, refreshRate := 50, escapeCoverage := 90, escapeFloor := 1
    escapeOperator := some ⟨70, .loopback⟩ }
  let crypto := S25Config.nodeCrypto (← scalar 12) (Encoding.bigValue own) user
  let .ok cfg := S25Config.checked policy 1 limits crypto | throw (IO.userError "fixture policy")
  let clock : Clock.Source := source.getD ⟨pure 1000, IO.monoNanosNow, ← IO.monoNanosNow⟩
  let shared ← S25State.create cfg clock persist
  -- Each file is a slot's 32-byte verifier and its role mask. The Duress slot comes first.
  let slot := fun file byte => do
    let enrolled ← IO.FS.readBinFile (dir / file)
    return ((⟨19, 1, 32, 1, 32⟩ : Argon2.Params), ByteArray.mk (Array.replicate 16 byte),
      enrolled.extract 0 32, Secret.byteAt enrolled 32)
  let localConfig : S25Ingress.Local := {
    wallet, coordinator, keys := ⟨coordinator, user, ⟨#[0x51]⟩⟩
    pinSlots := ← Configuration.PinSlots.load (← slot "first.slot" 2) (← slot "second.slot" 1)
    pinBudget := { maxAttempts := 1 }
    carrierSalt := ByteArray.mk (Array.replicate 16 0x90)
    preflight := fun _ groups => do
      readPreflight
      return {
        fresh := !fail
        stamp := 17
        tipMtp := some 200
        prevouts := groups.flatten.map (fun point => ⟨⟨point, 10000, [0x51], [0x51]⟩, some 100⟩) }
    send := fun _ _ _ _ _ fence => do
      sendRelay
      let _ ← fence do
        let submitted ← IO.Promise.new
        submitted.resolve (.ok ())
        return some submitted
      peerAnswer
      return .taken }
  return ⟨shared, localConfig, ⟨1, wallet, manifest, [⟨⟨2, "", "", "", []⟩, .empty, peer⟩], false⟩, 10000, 600, ← Std.Mutex.new {},
    ← Std.Mutex.new {}, holdMs⟩

def snapshot (service : S25Ingress.Service) : IO S25.NodeState := do
  let job ← Locks.spawn service.shared.snapshot
  IO.ofExcept (← IO.wait job)

def zero (bytes : ByteArray) : Bool := !Secret.anyByte bytes (· != 0)

/-- Polls instead of racing a sleeping task, which would hold process exit until it wakes. -/
def within (millis : Nat) (task : Task α) : BaseIO Bool := do
  for _ in [:millis / 10] do
    unless ← IO.hasFinished task do IO.sleep 10
  IO.hasFinished task

/-- The sending workers run after the reply. True once every Carrier has left the outbox. -/
def drained (service : S25Ingress.Service) : IO Bool := do
  for _ in [:300] do
    if (← snapshot service).effectJournal.relays.isEmpty then return true
    IO.sleep 10
  return false

def send (service : S25Ingress.Service) (dir : System.FilePath) (file : String)
    (channel := false) (responded : Option (IO.Promise Unit) := none) : IO Routes.Reply := do
  let some bytes ← Verifier.readAtMost (dir / file) 1048576
    | throw (IO.userError "cannot read S25 fixture")
  let reply ← if channel then service.channel bytes.size (pure (.body bytes))
    else service.sign bytes.size (fun _ => pure bytes) responded
  check (zero bytes) (if channel then "S25 channel raw envelope was not wiped" else "S25 sign raw body was not wiped")
  return reply

def json (reply : Routes.Reply) : IO Json :=
  IO.ofExcept ((Json.parse (String.fromUTF8! reply.body)).mapError IO.userError)

def field (js : Json) (path : List String) : Option Json :=
  path.foldlM (fun js key => (js.getObjVal? key).toOption) js

private def refusal (reply : Routes.Reply) (code checkName : String) : IO Unit := do
  let value ← json reply
  check (reply.status == 200 && field value ["refusal", "code"] == some (.str code) &&
    field value ["refusal", "check"] == some (.str checkName)) s!"S25 expected refusal {code}/{checkName}: {value.compress}"

def accepted (reply : Routes.Reply) : IO Unit := do
  check (reply.status == 200 && (field (← json reply) ["accepted", "commitment_id"]).isSome) "S25 expected acceptance"

/-- An accepted request once its Carrier has left the outbox: the sending workers run after
    the reply, and the steps that follow read the settled state. -/
def sent (service : S25Ingress.Service) (dir : System.FilePath) (file : String) : IO Unit := do
  accepted (← send service dir file)
  check (← drained service) "S25 accepted request kept its Carrier queued"

private def routing (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir { channelPermits := 1 }
  let read ← IO.mkRef false
  let signTooLarge ← service.sign (Wire.maxBodyBytes + 1) (fun _ => do read.set true; pure .empty)
  check (signTooLarge.status == 413 && !(← read.get)) "S25 sign read past the body limit"
  for name in ["removed-rungs", "removed-clawback", "unknown", "duplicate"] do
    check ((← send service dir (name ++ ".json")).status == 400) "S25 removed or duplicate signing field accepted"
  let taken ← IO.Promise.new
  let finish ← IO.Promise.new
  let owner ← service.shared.spawnOwner .channel fun _ => do
    taken.resolve ()
    let _ ← IO.wait finish.result?
  let _ ← IO.wait taken.result?
  try
    let limited ← service.channel 1 (do read.set true; pure .malformed)
    check (limited.status == 429 && !(← read.get)) "S25 channel read before permit"
    service.shared.poisonLatch
    let poisoned ← service.channel 1 (do read.set true; pure .malformed)
    check (poisoned.status == 500 && !(← read.get)) "S25 channel poison lost to saturation or body read"
  finally
    finish.resolve ()
    let _ ← IO.wait owner

private def spend (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let first ← send service dir "normal.json"
  accepted first
  check (← drained service) "S25 accepted Spend kept its Carrier queued"
  let staged ← snapshot service
  check (staged.candidates.length == 2 && staged.retainedHistory.accepted.length == 2 &&
    staged.candidates.all (!·.opened) && staged.inFlightTokens.isEmpty && staged.reservedRelayBytes == 0)
    "S25 Spend acceptance lost history, token cleanup, or closed candidates"
  let replay ← send service dir "replay.json"
  check (replay.body == first.body) "S25 accepted replay changed the reply"
  refusal (← send service dir "refresh.json") "REFRESH_SUBORDINATED" "refresh_subordination"
  let counted ← send service dir "exact.channel" true
  check (counted.status == 200) "S25 exact Carrier did not acknowledge"
  let opened ← snapshot service
  check (!opened.armed && opened.candidates.any (fun c => c.role == .hot && c.opened)) "S25 Normal holder decision did not open"
  let cache ← send service dir "refuse.json"
  refusal cache "DEST_NOT_ALLOWED" "destination_allowlist"
  check ((field (← json cache) ["refusal", "faults", "entries"]).isSome) "S25 decoded fault list missing"
  let hit ← send service dir "refuse-alt.json"
  check (hit.body == cache.body) "S25 principal-only cached refusal changed the reply"
  check ((← send service dir "refuse-malformed.json").status == 400) "S25 cached refusal masked gate 17"
  let failed ← fixture dir (fail := true)
  refusal (← send failed dir "normal.json") "PSBT_INCONSISTENT" "prevout_ground_truth"
  let exited ← snapshot failed
  check (exited.inFlightTokens.isEmpty && exited.reservedRelayBytes == 0 && exited.selectedSlots.isEmpty &&
    exited.intents.any (fun i => i.boundPair.isSome && !i.ruling)) "S25 gate 21 leaked the provisional owner or binding"
  let limited ← fixture dir { relayBytes := 1 }
  refusal (← send limited dir "normal.json") "HISTORY_CAPACITY" "relay_outbox_capacity"
  let exhausted ← snapshot limited
  check (exhausted.nonceLog.length == 1 && exhausted.intents.isEmpty && exhausted.inFlightTokens.isEmpty)
    "S25 fanout exhaustion failed to consume the nonce without staging"
  let budget ← fixture dir
  refusal (← send budget dir "bad-pin.json") "BAD_PIN" "pin"
  refusal (← send budget dir "duress.json") "BAD_PIN" "pin_attempt_budget"
  check ((← snapshot budget).intents.any (fun i => i.localDuress && !i.ruling)) "S25 budget-exhaustion intent was not staged"
  let fresh ← fixture dir
  let job ← fresh.shared.spawnOwner .sign fun owner => do
    let expired ← owner.chargePin fresh.localConfig.pinBudget .invalid 1000 id
    let valid ← owner.chargePin fresh.localConfig.pinBudget .normal 1200 id
    return expired.any (fun (env, charge) => env.committed == some (some .expiry) && charge.isNone) &&
      valid.any (fun (env, charge) => env.committed == some none && charge.any (·.decision == .pass))
  check ((← IO.ofExcept (← IO.wait job)) == some true) "S25 commit hold lost gate 13's decision or charged an expired Spend"

private def carrier (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  sent service dir "duress.json"
  let before ← snapshot service
  check (!before.armed) "S25 Duress armed before the decision"
  let stale ← send service dir "alternate-stale.channel" true
  check (stale.status == 429 && field (← json stale) ["retry_after_secs"] == some (toJson (30 : Nat)))
    "S25 outer-stale alternate did not produce a receipt"
  let after ← snapshot service
  check (!after.armed && after.alternateWork.isNone && after.channelReplay.isEmpty) "S25 outer-stale receipt gained authority"
  check ((← send service dir "alternate.channel" true).status == 200) "S25 alternate Carrier did not acknowledge"
  let armed ← snapshot service
  check (armed.armed && armed.candidates.any (fun c => c.role == .hot && c.opened) &&
    armed.intents.any (fun i => i.retired && i.committed) && armed.inFlightTokens.isEmpty)
    "S25 Duress holder decision did not open, arm, and retire atomically"
  let padding ← send service dir "padding.channel" true
  check (padding.status == 400 && field (← json padding) ["reason"] == some (.str "MALFORMED_PAYLOAD"))
    "S25 malformed inner padding did not follow envelope admission"
  let replay ← send service dir "padding.channel" true
  check (replay.status == 400 && field (← json replay) ["reason"] == some (.str "REPLAYED_NONCE"))
    "S25 malformed inner payload failed to consume the authenticated envelope nonce"
  let version ← send service dir "version.channel" true
  check (version.status == 400 && field (← json version) ["reason"] == some (.str "BAD_PROTOCOL_VERSION"))
    "S25 wrong channel revision did not precede authentication"
  let kind ← send service dir "unknown-kind.channel" true
  check (kind.status == 400 && field (← json kind) ["reason"] == some (.str "UNKNOWN_MSG_TYPE"))
    "S25 unknown channel type did not follow authentication"
  let relayed ← fixture dir
  let firstRelay ← send relayed dir "exact.channel" true
  let received ← snapshot relayed
  check (firstRelay.status == 200 && received.candidates.length == 2 &&
    received.candidates.all (·.opened) && received.inFlightTokens.isEmpty)
    "S25 fresh channel Spend did not complete ingress and count its sender"
  let other ← fixture dir
  sent other dir "refresh.json"
  let refreshed ← snapshot other
  check (refreshed.candidates.any (fun c => c.role == .refresh && c.opened) && refreshed.pendingLog.isEmpty &&
    refreshed.hotLedger.isEmpty && refreshed.retainedHistory.accepted.length == 1) "S25 Refresh was not registered open"
  let unauthorized ← fixture dir
  let replacement := { unauthorized with localConfig := { unauthorized.localConfig with
    preflight := fun refresh groups => do
      let view ← unauthorized.localConfig.preflight refresh groups
      return { view with unconfirmedClaims := groups.flatten } } }
  let rejected ← send replacement dir "refresh.json"
  refusal rejected "UNKNOWN_INPUT" "replacement_inputs"
  let fault := Json.mkObj [("input", toJson (0 : Nat)), ("code", .str "UNKNOWN_INPUT")]
  check (field (← json rejected) ["refusal", "faults", "entries"] == some (.arr #[fault]))
    "S25 Refresh missing replacement input fault"

/-- `SPN-8`: a finalized script or witness, even an empty one, a witness script that is not the
    sealed one and a malformed derivation field of an output are refused HTTP 400 in every member, and so is a
    length or a field's type in a longer form than it needs (`WIR-5`). The refusal comes after the PIN gates, consumes
    the nonce and leaves no candidate, replay entry or relay. -/
private def witnessFields (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  for role in ["refresh", "hot", "escape"] do
    for name in ["script-empty", "script-other", "script-longer", "scriptsig-empty", "scriptsig",
        "scriptwitness-empty", "scriptwitness", "key-65", "no-point", "value-3", "value-5",
        "long-key", "long-type", "long-value", "long-end", "long-script"] do
      let file := s!"field-{role}-{name}.json"
      check ((← send service dir file).status == 400) s!"S25 a refused input field was decoded: {role} {name}"
      refusal (← send service dir file) "NONCE_REPLAYED" "coord_nonce"
  let left ← snapshot service
  check (left.candidates.isEmpty && left.replayKeys.isEmpty && left.effectJournal.relays.isEmpty)
    s!"S25 a refused input field left {left.candidates.length} candidates, {left.replayKeys.length} replay entries, {left.effectJournal.relays.length} relays"
  refusal (← send service dir "field-bad-pin.json") "BAD_PIN" "pin"
  for pin in ["normal", "duress"] do
    let patient ← fixture dir (holdMs := 8000)
    let carried ← IO.asTask (prio := .dedicated) (send patient dir s!"unrelayed-{pin}.channel" true)
    check (← within 4000 carried) "S25 a Carrier that nothing relays held its sender for the whole window"
    check ((← IO.ofExcept (← IO.wait carried)).status == 200) "S25 a Carrier that nothing relays was not acknowledged"
  sent (← fixture dir) dir "field-refresh-sealed.json"
  sent (← fixture dir) dir "field-spend-sealed.json"

/-- `SPN-26`'s order on the node: a signature over an input with no value does not verify and leaves no
    history (`SPN-26`), a vault fan-out has no class and is not cached (`CHN-30`), an overspend is no
    consistent transaction, whatever leaves the vault (`POL-12`), and an Escape over another coin than its Hot
    is no pair (`CHN-23`). -/
private def refusalOrder (dir : System.FilePath) : IO Unit := do
  let mut wrong := []
  for (file, code, gate, cached, history) in [("no-value", "USER_SIG_INVALID", "user_signature", 0, 0),
      ("fan-out", "PSBT_INCONSISTENT", "transaction_class", 0, 1),
      ("overspend", "PSBT_INCONSISTENT", "psbt_consistency", 1, 1),
      ("unpaired", "PSBT_INCONSISTENT", "escape:psbt_consistency", 0, 1)] do
    let service ← fixture dir
    let reply ← json (← send service dir (file ++ ".json"))
    let left ← snapshot service
    unless ["code", "check"].map (fun name => field reply ["refusal", name]) == [some (.str code), some (.str gate)] &&
        (left.replayKeys.length, left.retainedHistory.evaluated.length) == (cached, history) do
      wrong := s!"{file} left {left.replayKeys.length} replay entries and {left.retainedHistory.evaluated.length} evaluated pairs: {reply.compress}" :: wrong
  check wrong.isEmpty s!"S25 refused against SPN-26's order: {wrong}"

private def history (dir : System.FilePath) : IO Unit := do
  let health := fun (s : S25Ingress.Service) => do (← S25Http.create s.shared).health
  let level := fun (s : S25Ingress.Service) (n : Nat) => do
    let value ← json (← health s)
    return field value ["history_used"] == some (toJson n)
  let limits : S25.Limits := { historySlots := 6 }
  let normal ← fixture dir limits
  let duress ← fixture dir limits
  check (← level normal 0) "S25 new guardian history was not zero"
  refusal (← send normal dir "no-value.json") "USER_SIG_INVALID" "user_signature"
  check (← level normal 0) "S25 history charged before signature verification"
  sent normal dir "history-normal.json"
  sent duress dir "duress.json"
  check ((← level normal 50) && (← level duress 50) && (← health normal).body == (← health duress).body)
    "S25 history level diverged under the two PINs"
  check ((← send duress dir "alternate.channel" true).status == 200 && (← snapshot duress).armed &&
    (← health normal).body == (← health duress).body) "S25 an arm changed the history level"

  let wall ← IO.mkRef 1000
  let clock : Clock.Source := ⟨wall.get, IO.monoNanosNow, ← IO.monoNanosNow⟩
  let service ← fixture dir { historyReferences := 12 } (source := some clock)
  let first ← send service dir "normal.json"
  accepted first
  check (← level service 0) "S25 history level counted the replay index"
  check ((← send service dir "replay.json").body == first.body && (← level service 0))
    "S25 exact replay changed the history level"
  let certificate : S25.RetirementCertificate := ⟨1, 2, 3, 4, 10, 19, 1, true⟩
  let job ← Locks.spawn fun worker => service.shared.finish worker fun state =>
    let entry : S25.EscapeEnvelope × S25.RetirementCertificate := (⟨1, 0, [], []⟩, certificate)
    let result := S25.Node.step service.shared.config state S25Clock.noInput .health
    { result with state.retainedHistory := state.retainedHistory.recordCertificate entry }
  IO.ofExcept (← IO.wait job)
  check ((← snapshot service).retainedHistory.retirementCertificates == [certificate] && (← level service 0))
    "S25 certificate changed the history level"
  wall.set 1200
  let job ← Locks.spawn fun worker => service.shared.prunePass worker
  discard (IO.ofExcept (← IO.wait job))
  check ((← snapshot service).replayKeys.isEmpty && (← level service 0)) "S25 replay pruning changed the history level"
  refusal (← send service dir "history-later.json") "DEST_NOT_ALLOWED" "destination_allowlist"
  check (← level service 50) "S25 later refusal lost the committed history charge"
  let cached := (← snapshot service).replayKeys.length
  wall.set 1300
  let job ← Locks.spawn fun worker => service.shared.prunePass worker
  discard (IO.ofExcept (← IO.wait job))
  check (cached == 1 && (← snapshot service).replayKeys.isEmpty && (← level service 50))
    "S25 replay pruning changed a history level above zero"
  let refresh ← fixture dir { historySlots := 4 }
  sent refresh dir "refresh.json"
  check (← level refresh 50) "S25 Refresh lost the committed history charge"

/-- `SPN-23`: a request refused at its PIN names the pair it carries when gate 20 would replay a refusal
    of its Spend: one recorded with this Escape, or with another once the history holds this pair. A pair
    that was accepted is named too, and one never seen is not. -/
private def boundAtCommit (dir : System.FilePath) : IO Unit := do
  let mismatch ← IO.mkRef false
  let service ← fixture dir
  let service := { service with localConfig := { service.localConfig with
    pinBudget := { maxAttempts := 9 }
    preflight := fun refresh groups => do
      let view ← service.localConfig.preflight refresh groups
      let amount := if ← mismatch.get then 9999 else 10000
      return { view with prevouts := view.prevouts.map fun coin => { coin with fact := { coin.fact with amount } } } } }
  let bound := fun (file nonce : String) => do
    refusal (← send service dir (file ++ ".json")) "BAD_PIN" "pin"
    let some intent := (← snapshot service).intents.find? (·.nonceKey == nonce.toUTF8.data.toList)
      | throw (IO.userError s!"S25 {nonce} left no intent")
    return intent.boundPair.isSome && intent.spendCommitId.isSome
  let unseen ← bound "refuse-bad-pin" "refuse-pin"
  mismatch.set true
  refusal (← send service dir "refuse.json") "PSBT_INCONSISTENT" "prevout_ground_truth"
  mismatch.set false
  refusal (← send service dir "refuse-alt.json") "DEST_NOT_ALLOWED" "destination_allowlist"
  let other ← bound "refuse-bad-pin-2" "refuse-pin-2"
  sent service dir "normal.json"
  let accepted ← bound "bad-pin" "bad-pin"
  check ((unseen, other, accepted) == (false, true, true))
    s!"S25 pair bound at gate 12: unseen {unseen}, refused with another Escape {other}, accepted {accepted}"

def fixtureClock (time : IO.Ref (Nat × Nat)) : Clock.Source :=
  ⟨Prod.fst <$> time.get, (fun t => t.2 * Clock.second) <$> time.get, 0⟩

/-- `SPN-23`: a pair that another request registers during this one's own chain preflight is not looked up
    again, so the refusal at gate 16 names none. -/
private def unboundAfterCommit (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let second ← IO.mkRef (pure () : IO Unit)
  let service ← fixture dir (source := some (fixtureClock clock)) (readPreflight := do (← second.modifyGet (·, pure ())))
  second.set do
    sent service dir "normal.json"
    clock.set (1197, 11)
  refusal (← send service dir "duress.json") "EXPIRY_TOO_SHORT" "delivery_horizon"
  let bound := (← snapshot service).intents.filterMap fun i =>
    if i.nonceKey == "duress".toUTF8.data.toList then some i.boundPair.isSome else none
  check (bound == [false]) s!"S25 pair registered after gate 12 was named: {bound}"

/-- `SPN-18`: the finish step of a request that its PIN refused, in a node that locked down in between. -/
private def refusedThenLocked (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let cfg := S25Ingress.evidence service.shared.config { valid := true }
  let token : S25.SpendToken := ⟨.sign, 0, 1⟩
  let auth : S25.AuthFields := { revision := 5, nonce := [1], expiry := 1200, policyVersion := 2, coordSig := [], shapeBytes := 1 }
  let member : S25.RawMember := { bytes := .empty, tx := { inputs := [], outputs := [] }, facts := [], userSigs := [], sizeLower := 0, sizeUpper := 0, retainedBytes := 0 }
  let request : S25.SpendRequest := ⟨auth, member, member, []⟩
  let env := { S25Clock.noInput with rawWall := 1000, nowMono := 10 }
  let held := S25.Node.step cfg (← snapshot service) env (.acquireSpendToken token)
  let admitted := (S25Ingress.beginSpend cfg token request held.state env).state
  check (admitted.rulingOwned token request) "S25 ruling fixture was not admitted"
  let answer := fun commit =>
    (S25Reply.encode cfg.policy .sign (S25Ingress.rulingStep cfg token request .finish { admitted with lockedDown := true }
      (S25Ingress.finishEnv commit env {})).obs)
  refusal (answer (some ({ env with committed := some none }, none))) "BAD_PIN" "pin"
  refusal (answer none) "FRAUD_SUSPECTED" "lockdown"

private def ruling (dir : System.FilePath) : IO Unit := do
  let entered ← IO.Promise.new
  let unblock ← IO.Promise.new
  let relaying ← IO.Promise.new
  let finishRelay ← IO.Promise.new
  let holdHandoff ← IO.mkRef false
  let service ← fixture dir (readPreflight := do
    entered.resolve ()
    let _ ← IO.wait unblock.result?) (sendRelay := do
    if ← holdHandoff.get then
      relaying.resolve ()
      let _ ← IO.wait finishRelay.result?)
  let job ← IO.asTask (prio := .dedicated) (send service dir "normal.json")
  try
    let entered ← IO.waitAny [entered.result?.map Option.isSome, job.map (fun _ => false)]
    check entered "S25 Spend did not reach detached preflight"
    let held ← snapshot service
    check (held.inFlightTokens.length == 1 && held.reservedRelayBytes > 0 &&
      held.intents.any (·.ruling)) "S25 preflight lacked a ruling reservation and token"
    refusal (← send service dir "refresh.json") "REFRESH_SUBORDINATED" "refresh_subordination"
    let response ← send service dir "exact.channel" true
    let after ← snapshot service
    check (response.status == 429 && after.inFlightTokens == held.inFlightTokens &&
      after.intents == held.intents && after.alternateWork.isNone) "S25 Carrier changed a live ruling owner"
    holdHandoff.set true
    unblock.resolve ()
    check (← within 4000 relaying.result?) "S25 Spend did not reach relay handoff"
    let pending ← send service dir "exact-retry.channel" true
    let waiting ← snapshot service
    check (pending.status == 429 && waiting.candidates.all (!·.opened) &&
      waiting.intents.all (!·.relayReady)) "S25 Carrier counted a peer before relay handoff"
  finally
    unblock.resolve ()
    finishRelay.resolve ()
  accepted (← IO.ofExcept (← IO.wait job))
  check (← drained service) "S25 ruled Spend kept its Carrier queued"
  let exited ← snapshot service
  check (exited.inFlightTokens.isEmpty && exited.reservedRelayBytes == 0 && exited.effectJournal.relays.isEmpty)
    "S25 ruling completion leaked a token or relay reservation"
  check ((← send service dir "exact-after-handoff.channel" true).status == 200 &&
    (← snapshot service).candidates.all (·.opened)) "S25 Carrier lost receipt after relay handoff"
  let failing ← fixture dir (readPreflight := throw (IO.userError "fixture preflight interrupted"))
  check ((← send failing dir "normal.json").status == 500) "S25 preflight interruption was swallowed"
  let unwound ← snapshot failing
  check (unwound.inFlightTokens.isEmpty && unwound.reservedRelayBytes == 0 &&
    unwound.nonceLog.all (·.owner.isNone) && unwound.intents.all (·.retired))
    "S25 preflight interruption leaked a ruling owner"

/-- A copy that arrives while the owner is ruling waits for the owner's relay to begin and is
    then counted, before any peer has answered that relay. A second copy from the same peer
    is answered at once. -/
private def heldReceipt (dir : System.FilePath) : IO Unit := do
  let entered ← IO.Promise.new
  let unblock ← IO.Promise.new
  let answer ← IO.Promise.new
  let service ← fixture dir (holdMs := 8000) (readPreflight := do
    entered.resolve ()
    let _ ← IO.wait unblock.result?) (peerAnswer := do
    let _ ← IO.wait answer.result?)
  let job ← IO.asTask (prio := .dedicated) (send service dir "normal.json")
  try
    check (← within 4000 entered.result?) "S25 Spend did not reach detached preflight"
    let held ← IO.asTask (prio := .dedicated) (send service dir "exact.channel" true)
    for _ in [:200] do
      if (← service.rulings.atomically get).rows.all (·.waiting.isEmpty) then IO.sleep 10
    check (!(← IO.hasFinished held)) "S25 Carrier was answered while its owner ruled"
    let second ← IO.asTask (prio := .dedicated) (send service dir "exact-retry.channel" true)
    check (← within 2000 second) "S25 second copy from one peer was held as well"
    unblock.resolve ()
    check (← within 4000 held) "S25 held Carrier outlasted the ruling"
    check ((← IO.ofExcept (← IO.wait held)).status == 200 && (← snapshot service).candidates.all (·.opened))
      "S25 held Carrier was not counted once the relay began"
  finally
    unblock.resolve ()
    answer.resolve ()
  accepted (← IO.ofExcept (← IO.wait job))
  check (← drained service) "S25 held Spend kept its Carrier queued"
  check ((← service.rulings.atomically get).rows.isEmpty) "S25 finished ruling stayed registered"

/-- `SPN-18`: a wrong PIN's back-off holds the answer and not the relay. On `/channel` it ends with the
    time that the sender still waits. The clock of the back-off stands still until the test moves it. -/
private def backoff (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let relayed ← IO.Promise.new
  let base ← fixture dir (source := some (fixtureClock clock)) (sendRelay := relayed.resolve ())
  let service := { base with localConfig := { base.localConfig with pinBudget := { backoff := [30] } } }
  let start ← IO.monoMsNow
  let carried ← IO.asTask (prio := .dedicated) (send service dir "bad-pin.channel" true)
  try
    check (← within 20000 relayed.result?) "S25 wrong PIN kept its Carrier for the back-off"
    check (← within 20000 carried) "S25 wrong PIN held its sender past the send deadline"
    check ((← IO.ofExcept (← IO.wait carried)).status == 200 && start + service.holdMs ≤ (← IO.monoMsNow))
      "S25 wrong PIN on a Carrier was answered before its back-off"
    let signed ← IO.asTask (prio := .dedicated) (send service dir "refuse-bad-pin.json")
    check (!(← within 500 signed)) "S25 wrong PIN was answered before its back-off"
    clock.set (1030, 40)
    refusal (← IO.ofExcept (← IO.wait signed)) "BAD_PIN" "pin"
  finally clock.set (1100, 110)

/-- Every Carrier stays with busy peers, yet each peer keeps one sending worker. -/
private def resendWorkers (dir : System.FilePath) : IO Unit := do
  let base ← fixture dir
  let workers ← IO.mkRef ([] : List (S25.NodeId × UInt64))
  let sends ← IO.mkRef 0
  let busy ← IO.mkRef true
  let service := { base with localConfig := { base.localConfig with send := fun _ peer _ _ _ _ => do
    let worker := (peer, ← IO.getTID)
    workers.modify fun seen => if seen.contains worker then seen else worker :: seen
    sends.modify (· + 1)
    return if ← busy.get then .busy 1 else .taken } }
  let files := (List.range 6).map (s!"resend-{·}.json")
  let response ← IO.Promise.new
  try
    for file in files do accepted (← send service dir file (responded := some response))
    check ((← sends.get) == 0) "S25 Carrier left before the sign response"
  finally response.resolve ()
  let held := do return (← snapshot service).effectJournal.relays.length
  let reserved ← held
  let wait := fun (done : IO Bool) => do
    for _ in [:100] do
      unless ← done do IO.sleep 100
    done
  let resent ← wait (return (← sends.get) ≥ 4)
  busy.set false -- before any check fails: queued rows would hold process exit
  check (reserved == files.length) "S25 busy Carriers lost their outbox reservations"
  check resent "S25 re-send workers stopped with rows queued"
  check ((← workers.get).length == 2) "S25 Carrier re-sends used more than one worker per peer"
  check (← wait (return (← held) == 0)) "S25 delivered Carriers kept their outbox reservations"
  check ((← service.resends.atomically get).rows.isEmpty) "S25 delivered Carriers stayed queued"
  let row := fun id deadline due => (⟨id, deadline, [⟨2, due, 0⟩], fun _ _ => pure .taken, fun _ => pure ()⟩ : S25Ingress.Resend)
  let queue : S25Ingress.Resends := { rows := [row 0 900 5, row 1 1200 3, row 2 1200 3] }
  check ((queue.pick 2 901).1.map (·.1.id) == some 0 && (queue.pick 2 900).1.map (·.1.id) == some 0)
    "S25 re-send allowed a later Carrier to overtake the first"
  let first := (S25Ingress.Relayed.unreachable.retry ⟨2, 0, 0⟩ 1 100).getD ⟨2, 0, 0⟩
  let limited := ((S25Ingress.Relayed.busy 9).retry first 5 3).getD ⟨2, 0, 0⟩
  let second := (S25Ingress.Relayed.unreachable.retry limited 10 100).getD ⟨2, 0, 0⟩
  check (first.due == 1001 && limited.due == 4005 && second.due == 2010 && second.failures == 2)
    "S25 Carrier backoff did not preserve its step on a bounded RATE_LIMITED wait"

private def alternateCapacity (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  sent service dir "normal.json"
  sent service dir "replay.json"
  let state ← snapshot service
  let [first, second] := state.intents | throw (IO.userError "S25 expected two independent Carrier memos")
  let env := { S25Clock.noInput with rawWall := 1000, nowEff := 1000 }
  let step := fun (state : S25.NodeState) (i : S25.HolderIntent) (n : Nat) =>
    let cfg := S25Ingress.evidence service.shared.config { valid := true, signatureTag := i.signatureTag + 1 }
    let header : S25.ChannelHeader := { peer := 2, authOk := true, nonce := List.replicate 16 0, sentAt := 1000 }
    let auth : S25.AuthFields := ⟨5, i.nonceKey, i.expiryWall, 2, [], 0⟩
    let principal := state.replayKeys.head?.map (·.key.principal)
    match principal with
    | none => none
    | some member => some (S25Ingress.resumeRelay cfg ⟨.channel, n, n⟩ header .fresh
        (.spend ⟨auth, member, member, []⟩) state env)
  let some active := step state first 0 | throw (IO.userError "S25 missing exact replay key")
  let some busy := step active.state second 1 | throw (IO.userError "S25 missing second replay key")
  let some work := active.state.alternateWork | throw (IO.userError "S25 did not claim alternate worker")
  check (busy.obs.status == 429 && busy.state.alternateWork == some work &&
    busy.state.intents == active.state.intents) "S25 alternate worker queued a second derivation"
  let cleaned := S25Ingress.alternateStep service.shared.config work.claim true busy.state env
  check (cleaned.state.alternateWork.isNone && cleaned.state.intents.all (fun i => i.alternates.isEmpty))
    "S25 alternate unwind leaked a pending claim"

def candidate (service : S25Ingress.Service) (role : S25.Role) : IO S25.Candidate := do
  let some c := (← snapshot service).candidates.find? (·.role == role)
    | throw (IO.userError "S25 partial fixture missing candidate")
  return c

def authorize (service : S25Ingress.Service) (c : S25.Candidate) (mode : S25.PartialMode)
    (view : S25.ChainView) : IO S25.PublicReply := do
  let job ← Locks.spawn fun worker => service.shared.authorizePartial worker c.id mode view
  let obs ← IO.ofExcept (← IO.wait job)
  let .reply result := obs.body | throw (IO.userError "S25 authorization returned no verdict")
  return result

def directView (service : S25Ingress.Service) (c : S25.Candidate) : IO S25.ChainView :=
  service.localConfig.preflight (c.role == .refresh) [c.checked.inputs]

/-- `CNF-158`: the mark of an exact Duress copy is read from its gate 12 write, while the copy is still in its
    chain preflight. The holder decision of the pair's first Normal Carrier opens and arms, and the Hot spend
    is frozen at its Hold. -/
private def boundInPreflight (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let entered ← IO.Promise.new
  let unblock ← IO.Promise.new
  let hold ← IO.mkRef false
  let service ← fixture dir (source := some (fixtureClock clock)) (readPreflight := do
    if ← hold.get then
      entered.resolve ()
      let _ ← IO.wait unblock.result?)
  sent service dir "normal.json"
  let hot ← candidate service .hot
  let pair := some (hot.id, (← candidate service .escape).id)
  let view ← directView service hot
  hold.set true
  let job ← IO.asTask (prio := .dedicated) (send service dir "duress.json")
  try
    check (← within 4000 entered.result?) "S25 Duress copy did not reach its chain preflight"
    let held ← snapshot service
    let bound := held.intents.any fun i =>
      i.nonceKey == "duress".toUTF8.data.toList && i.ruling && i.localDuress && i.boundPair == pair
    check ((← send service dir "exact.channel" true).status == 200) "S25 first Normal Carrier did not acknowledge"
    let opened := (← candidate service .hot).opened
    let armed := !held.armed && (← snapshot service).armed
    clock.set (1040, 50)
    let released := (← authorize service hot .localWitness view) == .ok
    check ((bound, opened, armed, released) == (true, true, true, false))
      s!"S25 Duress copy in its preflight: bound {bound}, Hot opened {opened}, armed {armed}, released at its Hold {released}"
  finally unblock.resolve ()
  let _ ← IO.ofExcept (← IO.wait job)

/-- `SPN-34`: the Hold of 40 seconds runs from the registration, here 3 seconds after the ingress. -/
private def holdStart (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let service ← fixture dir (source := some (fixtureClock clock)) (readPreflight := clock.set (1003, 13))
  let reply ← json (← send service dir "normal.json")
  check (["first_seen", "remaining_secs"].map (field reply ["accepted", ·]) == [some (toJson 1000), some (toJson 43)])
    s!"S25 Hold did not run from the registration: {reply.compress}"

private def authorization (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let service ← fixture dir (source := some (fixtureClock clock))
  sent service dir "normal.json"
  let hot ← candidate service .hot
  let view ← directView service hot
  check ((← authorize service hot .localWitness view) == .error .eligibility) "S25 closed Hot gained authority"
  check ((← send service dir "exact.channel" true).status == 200) "S25 Hot Carrier did not open"
  clock.set (1040, 49)
  check ((← authorize service hot .localWitness view) == .error .eligibility) "S25 Hold released early"
  clock.set (1040, 50)
  let watchedOnly := { view with watched := view.prevouts.map S25.Coin.fact, prevouts := [] }
  check ((← authorize service hot .localWitness watchedOnly) == .error .evidence) "S25 Hot used watched-only evidence"
  let st ← snapshot service
  let cfg := service.shared.config
  let env := { S25Clock.noInput with rawWall := 1040, nowMono := 50, preflight := view }
  let reserved : S25.NonceRecord := { key := [9], expiry := 1200, monoDeadline := none, relayBytes := cfg.limits.outboxBytes - 689 }
  let blocked := { st with nonceLog := [reserved] }
  let queued := S25State.authorizeStep cfg hot.id (.publicTransport 2) blocked env
  let withheld := S25State.authorizeStep cfg hot.id .localWitness blocked env
  let room := { st with nonceLog := [{ reserved with relayBytes := reserved.relayBytes - 1 }] }
  let fits := S25State.authorizeStep cfg hot.id (.publicTransport 2) room env
  check (fits.obs.body == .reply .ok && fits.state.effectJournal.queue.length == 1) "S25 partial that fits was not queued"
  check (cfg.limits.outboxBytes == 64 * 1024 * 1024 && cfg.limits.relayBytes == 56 * 1024 * 1024 &&
    queued.obs.body == .reply (.error .queue) &&
    queued.state.effectJournal == blocked.effectJournal && withheld.obs.body == .reply .ok &&
    withheld.state.effectJournal.queue.isEmpty) "S25 outbox cap applied to the wrong authority"
  let faulty := { st with effectJournal := { st.effectJournal with integrityFault := true } }
  for mode in [.localWitness, .publicTransport 2] do
    let refused := S25State.authorizeStep cfg hot.id mode faulty env
    check (refused.obs.body == .reply (.error .integrity) && refused.effects.isEmpty)
      "S25 journal integrity fault granted authority"
  for flag in [fun (c : S25.Candidate) => { c with terminal := true },
               fun (c : S25.Candidate) => { c with wasBroadcast := true }] do
    let retired := st.updateCandidate hot.id flag
    check ((S25State.authorizeStep cfg hot.id .localWitness retired env).obs.body == .reply (.error .eligibility))
      "S25 terminal or broadcast Hot granted authority"
  check ((← authorize service hot .localWitness view) == .ok) "S25 mature Hot local witness was refused"
  check ((← authorize service hot (.publicTransport 2) view) == .ok) "S25 mature Hot partial was refused"
  let exposed ← snapshot service
  check (exposed.effectJournal.rows.length == 1 && exposed.effectJournal.queue.length == 1 &&
    exposed.hotLedger.all (·.exposed) && exposed.effectJournal.rows.all (fun row =>
      row.gen == hot.gen && row.originalDeadline == hot.fireAt + cfg.policy.slack))
    "S25 Hot authorized without its exact exposed journal row"
  let corrupt := { exposed with effectJournal := { exposed.effectJournal with rows := [] } }
  let refused := S25State.dispatchStep cfg exposed.effectJournal.cursor corrupt env
  check (refused.effects.isEmpty && refused.state.effectJournal.integrityFault)
    "S25 partial dispatch trusted an unjournaled queue row"
  let some entry := exposed.effectJournal.queue.head? | throw (IO.userError "S25 missing queued partial")
  clock.set (2^64, 50)
  let claim ← Locks.spawn fun worker => service.shared.dispatchPartial worker entry.id fun _ _ => pure .sent
  let write ← Locks.spawn fun worker => service.shared.partialWriteFence worker entry (pure none)
  check ((← IO.wait claim).isOk == false && (← IO.wait write).isOk == false &&
    !(← service.shared.latches).poisoned && (← snapshot service).effectJournal == exposed.effectJournal)
    "S25 clock error poisoned the partial write locks or changed the journal"
  clock.set (1040, 50)
  service.shared.poisonLatch
  check ((← authorize service hot (.publicTransport 2) view) != .ok) "S25 poison granted partial authority"

  clock.set (1000, 10)
  let refresh ← fixture dir (source := some (fixtureClock clock))
  sent refresh dir "refresh.json"
  let c ← candidate refresh .refresh
  let direct ← directView refresh c
  check ((← authorize refresh c .localWitness direct) == .ok) "S25 Refresh direct authority was refused"
  sent refresh dir "refresh-bump.json"
  let bumped ← candidate refresh .refresh
  let replaced := { direct with allowedReplacement := some c.checked.txid, unconfirmedClaims := c.checked.inputs }
  check ((← authorize refresh bumped .localWitness replaced) == .ok) "S25 authorized Refresh replacement was refused"
  check ((← authorize refresh c .localWitness replaced) == .error .evidence)
    "S25 Refresh replaced the same resident transaction"
  let before ← snapshot refresh
  let inflight := { before with inFlightTokens := [⟨.sign, 0, 0⟩] }
  let env := { S25Clock.noInput with rawWall := 1000, nowMono := 10, preflight := direct }
  check ((S25State.authorizeStep refresh.shared.config c.id .localWitness inflight env).obs.body ==
    .reply (.error .eligibility)) "S25 Refresh ignored an in-flight Spend"
  sent refresh dir "normal.json"
  check ((← authorize refresh c .localWitness direct) == .error .eligibility) "S25 Refresh ignored a live Hold"

  let duress ← fixture dir (source := some (fixtureClock clock))
  sent duress dir "duress.json"
  -- A Carrier refused at gate 14 arms and the cutoff latches Lockdown. The first Carrier's last holder comes
  -- after both.
  refusal (← send duress dir "bad-pin.json") "BAD_PIN" "pin"
  let _ ← send duress dir "locking.json"
  check ((← send duress dir "locking.channel" true).status == 200) "S25 arming Carrier was refused"
  let armed ← snapshot duress
  clock.set (armed.overlayDeadline, 70)
  let tick ← Locks.spawn duress.shared.deadlineTick
  IO.ofExcept (← IO.wait tick)
  let locked ← snapshot duress
  check (locked.lockedDown && locked.candidates.all (!·.opened)) "S25 arming Carrier opened another pair"
  refusal (← send duress dir "replay.json") "FRAUD_SUSPECTED" "lockdown"
  check ((← send duress dir "exact.channel" true).status == 200 &&
    (← snapshot duress).nonceLog == locked.nonceLog) "S25 Lockdown admitted a relayed Spend"
  let counted := (← send duress dir "alternate.channel" true).status
  let opened := (← snapshot duress).candidates.map (·.opened)
  check ((counted, opened) == (200, [true, true])) s!"S25 Lockdown lost a holder: HTTP {counted}, opened {opened}"
  let done ← snapshot duress
  let finished := done.intents.filter (fun i => i.committed && S25Ingress.awaitsReceipt locked i.nonceKey)
  check (finished.length == 1 && finished.all (fun i => done.nonceLog.any (·.key == i.nonceKey) &&
    !S25Ingress.awaitsReceipt done i.nonceKey)) "S25 a late copy of a finished Carrier costs a signature check in Lockdown"
  check ((← send duress dir "alternate-late.channel" true).status == 200 && (← snapshot duress).intents == done.intents)
    "S25 Lockdown answered a late copy of a finished Carrier differently"
  let escape ← candidate duress .escape
  let hot ← candidate duress .hot
  check ((← authorize duress hot .localWitness (← directView duress hot)) == .error .eligibility)
    "S25 armed Lockdown authorized Hot"
  let view ← directView duress escape
  let missing := { view with packageChecked := true }
  let below := { missing with preWitness := some ⟨escape.gen, escape.checked, view.stamp⟩ }
  let stale := { below with preWitness := some ⟨escape.gen + 1, escape.checked, view.stamp⟩ }
  check ((← authorize duress escape .localWitness stale) == .error .evidence)
    "S25 Escape accepted stale-generation pre-witness evidence"
  check ((← authorize duress escape .localWitness view) == .error .evidence)
    "S25 Escape authorized without pre-witness fee evidence"
  check ((← authorize duress escape .localWitness below) == .ok) "S25 below-floor Escape authority was refused"
  let escaped ← snapshot duress
  check (escaped.lockedDown && escaped.armed && escaped.effectJournal.queue.isEmpty &&
    escaped.effectJournal.rows.length == 1 && escaped.retainedHistory.cohorts == [(escape.id, [escape.id])])
    "S25 first Escape authorization failed to fix its cohort"

/-- `SPN-45`, `CNF-31`: only a pending Spend holds a Refresh off. Before the duress delay has run, one is
    accepted and released after a refused Spend that reached its quorum, and after a repeated request for a
    settled one that did. Both PINs give the same answers, and the Duress PIN has armed the node. -/
private def refreshAfterSpend (dir : System.FilePath) : IO Unit := do
  for (pin, refused, again) in [("Normal", "over-normal", "replay"), ("Duress", "over-duress", "duress")] do
    for settled in [false, true] do
      let clock ← IO.mkRef (1000, 10)
      let service ← fixture dir (source := some (fixtureClock clock))
      let spend := if settled then again else refused
      if settled then
        sent service dir "normal.json"
        check ((← send service dir "exact.channel" true).status == 200) "S25 Hot Carrier did not open"
        refusal (← send service dir "refresh.json") "REFRESH_SUBORDINATED" "refresh_subordination"
        let hot ← candidate service .hot
        clock.set (1041, 51)
        let view ← directView service hot
        let job ← Locks.spawn fun worker => service.shared.observeSettlement worker view ⟨hot.checked.tx, view.stamp, true, false⟩
        let _ ← IO.ofExcept (← IO.wait job)
        -- A settled Hot caps the cutoff until its window closes (`DUR-13`). After that the whole delay runs.
        clock.set (1052, 62)
        sent service dir s!"{spend}.json"
      else
        refusal (← send service dir s!"{spend}.json") "HOT_BUDGET_EXCEEDED" "hot_budget"
        check (← drained service) "S25 refused Spend kept its Carrier queued"
      check ((← send service dir s!"{spend}.channel" true).status == 200) "S25 Carrier of a quorum was refused"
      let state ← snapshot service
      let arms := state.armed == (pin == "Duress") && (!state.armed || (← clock.get).1 < state.overlayDeadline)
      let reply ← send service dir "refresh-other.json"
      let taken := (field (← json reply) ["accepted", "commitment_id"]).isSome
      let released ← if !taken then pure false else do
        let c ← candidate service .refresh
        pure ((← authorize service c .localWitness (← directView service c)) == .ok)
      check ((arms, taken, released) == (true, true, true))
        s!"S25 Refresh after a Spend, settled {settled}, {pin} PIN: armed in time {arms}, released {released}, answered {(← json reply).compress}"

private def receivePartials (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let service ← fixture dir (source := some (fixtureClock clock))
  sent service dir "normal.json"
  let hot ← candidate service .hot
  let rejected := fun file reason => do
    let reply ← send service dir s!"partial-{file}.channel" true
    check (reply.status == 400 && field (← json reply) ["reason"] == some (.str reason))
      s!"S25 partial {file} rejection order"
  rejected "pad" "MALFORMED_PAYLOAD"
  rejected "hash" "WRONG_USER_SIG_HASH"
  rejected "input" "WRONG_INPUT"
  rejected "signature" "BAD_PARTIAL_SIG"
  check ((← send service dir "partial-good.channel" true).status == 200) "S25 valid remote partial was refused"
  let first ← candidate service .hot
  check (first.gen == hot.gen && first.partials.length == 1 && !first.opened)
    "S25 remote partial opened or changed the candidate generation"
  check ((← send service dir "partial-duplicate.channel" true).status == 200 &&
    (← candidate service .hot).partials == first.partials) "S25 later remote signature replaced the first"
  clock.set (1201, 70)
  rejected "wallet" "PAYLOAD_WALLET_MISMATCH"
  rejected "signer" "SIGNER_MISMATCH"
  rejected "sighash" "WRONG_SIGHASH_TYPE"
  let held ← snapshot service
  check (held.candidates.any (·.id == hot.id) && held.hotLedger.length == 1)
    "S25 partial envelope checks reached expiry eviction"
  let expired ← send service dir "partial-expired.channel" true
  let refunded ← snapshot service
  check (expired.status == 409 && field (← json expired) ["status"] == some (.str "UNKNOWN_CANDIDATE") &&
    (S25.Candidate.find refunded hot.id).isNone && refunded.hotLedger.isEmpty)
    "S25 partial expiry did not precede txid and atomically refund"
  check (refunded.effectJournal.rows.isEmpty) "S25 remote witness granted local authority"
  let cfg := service.shared.config
  let state := { held with coordHighWater := 1201 }
  let env := { S25Clock.noInput with rawWall := 1199 }
  let msg : S25.PartialMessage := ⟨cfg.policy.wallet, hot.id, 0, 0, true, 0, 2, []⟩
  let header : S25.ChannelHeader := { peer := 2, authOk := true, nonce := [], sentAt := 1199 }
  let rolledBack := S25Partial.admittedStep cfg header msg state env
  check (rolledBack.obs.status == 409 && (S25.Candidate.find rolledBack.state hot.id).isNone &&
    rolledBack.state.hotLedger == held.hotLedger) "S25 effective expiry refunded before raw expiry"
  clock.set (1000, 10)
  let delayed ← fixture dir (source := some (fixtureClock clock))
  sent delayed dir "duress.json"
  clock.set (1195, 70)
  check ((← send delayed dir "alternate.channel" true).status == 200)
    "S25 delayed Escape Carrier failed"
  let escape ← candidate delayed .escape
  clock.set (1205, 80)
  let atClose ← send delayed dir "partial-delayed.channel" true
  check (atClose.status == 400 && field (← json atClose) ["reason"] == some (.str "WRONG_TXID") &&
    (S25.Candidate.find (← snapshot delayed) escape.id).isSome)
    "S25 partial ignored the selected slot window close"

def ready : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "READY"
  out.flush
  let _ ← (← IO.getStdin).getLine

def partialTests (directory : String) (hold := false) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  authorization dir
  receivePartials dir
  if hold then
    let service ← fixture dir
    sent service dir "normal.json"
    check ((← send service dir "partial-good.channel" true).status == 200) "S25 partial heap fixture refused a valid share"
    ready
  else IO.println "S25 partial receive and authorization fixtures passed"
  return 0

def partialDispatch (directory endpoint mode : String) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  let clock ← IO.mkRef (1000, 10)
  let service ← fixture dir (source := some (fixtureClock clock))
  sent service dir "normal.json"
  check ((← send service dir "exact.channel" true).status == 200) "S25 dispatch Carrier did not open"
  let hot ← candidate service .hot
  clock.set (1040, 50)
  check ((← authorize service hot (.publicTransport 2) (← directView service hot)) == .ok)
    "S25 dispatch fixture failed to authorize"
  let queued := (← snapshot service).effectJournal
  let members := service.identity.members.map (fun m => { m with peer.endpoints := [endpoint] })
  let identity := { service.identity with members }
  let key ← scalar 12
  let start := do
    let job ← Locks.spawn fun worker =>
      S25Partial.dispatchPartial service.shared worker queued.cursor identity key endpoint 2 65536 2
    IO.ofExcept (← IO.wait job)
  let interrupt := fun (beforeWrite : BaseIO Unit) => do
    let job ← Locks.spawn fun worker =>
      S25Partial.dispatchPartial service.shared worker queued.cursor identity key endpoint 2 65536 2 beforeWrite
    IO.ofExcept (← IO.wait job)
  if mode == "poison" then
    check ((← interrupt service.shared.poisonLatch).isNone) "S25 poisoned partial reached the write callback"
    let after := (← snapshot service).effectJournal
    check (after == queued) "S25 poison changed the queued partial or journal"
  else if mode == "race" then
    -- The hook runs after the fence read the guard, on the worker holding sign and store.
    let stalled ← IO.mkRef false
    let paused := fun (poison : Bool) => do
      let opened := (← System.FilePath.readDir "/proc/self/fd").size
      let job ← Locks.spawn fun worker =>
        S25Partial.dispatchPartial service.shared worker queued.cursor identity key endpoint 2 65536 2
          (beforeWrite := if poison then do
            let latch ← IO.asTask (prio := .dedicated) service.shared.poisonLatch
            unless ← within 5000 latch do stalled.set true
          else pure ())
      let delivery ← IO.ofExcept (← IO.wait job)
      return (delivery, (← System.FilePath.readDir "/proc/self/fd").size == opened)
    let (positive, closedPositive) ← paused false
    check (positive == some .retry) "S25 paused unpoisoned partial was not delivered"
    let delivered := (← snapshot service).effectJournal
    let (poisoned, closedPoisoned) ← paused true
    check (poisoned.isNone && !(← stalled.get)) "S25 poison inside the write fence reached the socket"
    check ((← snapshot service).effectJournal == delivered) "S25 poison race changed the journal"
    check (closedPositive && closedPoisoned) "S25 partial dispatch leaked a descriptor"
  else
    check ((← start) == some .retry) "S25 first partial dispatch did not keep a retry"
    let retry := (← snapshot service).effectJournal
    check (retry.queue == queued.queue && retry.rows == queued.rows &&
      retry.partialAttempts == [⟨queued.cursor, hot.gen, 1, .retry⟩]) "S25 retry lost the exact journal binding"
    if mode == "expiry" then
      check ((← interrupt (clock.set (1051, 61))).isNone) "S25 partial retry ignored the original deadline"
      check ((← snapshot service).effectJournal.queue.isEmpty)
        "S25 expired dispatch was left queued"
    else
      check ((← start) == some .sent) "S25 partial retry did not deliver"
      let after := (← snapshot service).effectJournal
      check (after.queue.isEmpty && after.rows == queued.rows &&
        after.partialAttempts == [⟨queued.cursor, hot.gen, 2, .sent⟩])
        "S25 dispatch completion changed the immutable row"
      check ((← authorize service hot (.publicTransport 2) (← directView service hot)) == .ok &&
        (← snapshot service).effectJournal.queue.isEmpty) "S25 dispatch duplicated a completed recipient entry"
  ready
  return 0

/-- The release pass's partial delivery to loopback endpoints, polled as the release driver
    polls it. `failover` pins three endpoints, with one second left before the deadline: the
    first refuses connections and the second never answers, so the third takes the partial.
    `limited` pins one endpoint, which answers in turn: wait 3 s, unknown candidate, then wait
    30 s once one second is left, then accepted. -/
def partialSchedule (directory endpoints mode : String) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  let clock ← IO.mkRef (1000, 10)
  let service ← fixture dir (source := some (fixtureClock clock))
  sent service dir "normal.json"
  check ((← send service dir "exact.channel" true).status == 200) "S25 dispatch Carrier did not open"
  let hot ← candidate service .hot
  clock.set (1040, 50)
  check ((← authorize service hot (.publicTransport 2) (← directView service hot)) == .ok)
    "S25 dispatch fixture failed to authorize"
  let some entry := (← snapshot service).effectJournal.queue.head?
    | throw (IO.userError "S25 dispatch fixture queued no partial")
  let late := max 1040 (entry.row.originalDeadline - 1)
  let members := service.identity.members.map fun m => { m with peer.endpoints := endpoints.splitOn "," }
  let identity := { service.identity with members }
  let limits : Configuration.Channel := {
    id := 1, nodes := [], expectedManifestHash := "", maxMsgBytes := 1048576, maxActiveCandidates := 16
    maxCandidateStoreBytes := 1048576, perPeerQuotaPerMin := 10, maxConcurrentRequests := 2
    maxResponseBytes := 65536, perSendDeadline := 5 }
  let key ← scalar 12
  let waits ← IO.mkRef []
  let pass := do
    let job ← Locks.spawn fun worker => do
      S25Runtime.dispatchPartials service.shared identity key limits none waits worker
        (← service.shared.snapshot worker)
    IO.ofExcept (← IO.wait job)
  let attempts := fun (state : S25.NodeState) =>
    ((state.effectJournal.partialAttempts.find? (·.effectId == entry.id)).map (·.count)).getD 0
  if mode == "failover" then
    clock.set (late, 50 + late - 1040)
    pass
  else
    for _ in [:200] do
      let state ← snapshot service
      if state.effectJournal.queue.isEmpty then break
      if attempts state ≥ 2 then clock.set (late, 50 + late - 1040)
      pass
      IO.sleep 100
  let after := (← snapshot service).effectJournal
  check (after.queue.isEmpty && after.partialAttempts.any (fun a => a.effectId == entry.id && a.outcome == .sent))
    "S25 partial schedule did not deliver its queued partial"
  ready
  return 0

/-- The listener does not read until poison returns. With `hold`, the writer keeps its link open
    inside the fence until the listener has drained, so only poison can stop the kernel's queue.
    Without it, the write hands every byte to the kernel and waits for its response. -/
def linkSever (directory endpoint : String) (size : Nat) (hold : Bool) : IO UInt32 := do
  let service ← fixture (System.FilePath.mk directory)
  let started ← IO.Promise.new
  let drained ← IO.Promise.new
  let fence : Http.WriteFence := fun write => do
    let submitted ← write
    started.resolve submitted.isSome
    if hold then
      let _ ← IO.wait drained.result?
    return submitted
  let post ← IO.asTask (prio := .dedicated) (Http.postChannel endpoint (Secret.buffer size)
    64 8000 (fun _ _ => pure ()) fence (link := some service.shared.link)).run
  check ((← IO.wait started.result?) == some true) "S25 link refused an unpoisoned write"
  IO.sleep 200
  service.shared.poisonLatch
  if hold then
    ready
    drained.resolve ()
  check (← within 4000 post) "S25 poison did not sever a registered write"
  check (match ← IO.wait post with | .ok (.error _) => true | _ => false) "S25 severed write reported delivery"
  unless hold do ready
  return 0

/-- One more `/sign`, whose parsed body stays allocated while the heap is scanned.
    A buffer its owner did not wipe is still there to find, whatever the allocator reuses.
    A relayed Spend comes last, so nothing allocates between its receive and the scan. -/
private def heldBody (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let some bytes ← Verifier.readAtMost (dir / "normal.json") 1048576
    | throw (IO.userError "cannot read S25 fixture")
  let .ok body ← Routes.readSign bytes.size (fun _ => pure bytes) | throw (IO.userError "S25 held body was refused")
  accepted (← service.signBody body)
  check (← drained service) "S25 held body kept its Carrier queued"
  let relay ← fixture dir
  check ((← send relay dir "exact.channel" true).status == 200) "S25 held relay was refused"
  check (← drained relay) "S25 held relay kept its Carrier queued"
  ready
  check (body.pin.size > 0) "S25 held body had no PIN"

/-- A peer's reply is read by its status and the members that status defines. A member it does
    not define is ignored whatever its value, and a malformed or duplicate member is not. -/
private def replyReading : IO Unit := do
  let read := fun status (text : String) => Sender.Reply.classify status text.toUTF8
  for (status, text, expected) in ([
      (200, "{\"status\":\"ACCEPTED\"}", .accepted),
      (200, "{ \"note\" : {\"a\":[1,-2.5e3,0.1,true,null,\"\\u0041\"]}, \"status\":\"ACCEPTED\" }", .accepted),
      (200, "{\"status\":\"ACCEPTED\",\"reason\":7}", .accepted),
      (400, "{\"status\":\"REJECTED\",\"detail\":{},\"reason\":\"WRONG_TXID\"}", .rejected "WRONG_TXID"),
      (409, "{\"candidate\":[],\"status\":\"UNKNOWN_CANDIDATE\"}", .unknown),
      (429, "{\"status\":\"RATE_LIMITED\",\"retry_after_secs\":7,\"queue\":3}", .limited 7),
      (429, "{\"status\":\"RATE_LIMITED\",\"queue\":3}", .limited 1),
      (200, "{\"status\":\"ACCEPTED\",\"status\":\"ACCEPTED\"}", .transport),
      (200, "{\"status\":\"ACCEPTED\",\"note\":}", .transport),
      (200, "{\"status\":\"ACCEPTED\",\"note\":01}", .transport),
      (200, "{\"status\":\"ACCEPTED\"} x", .transport),
      (200, "{\"note\":\"ACCEPTED\"}", .transport),
      (429, "{\"status\":\"RATE_LIMITED\",\"retry_after_secs\":\"7\"}", .transport),
      (400, "{\"status\":\"REJECTED\"}", .transport)] : List (Nat × String × Sender.Reply)) do
    check (read status text == expected) s!"S25 peer reply read differently: {status} {text}"

def run (directory : String) (hold := false) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  replyReading
  routing dir
  heldReceipt dir
  backoff dir
  spend dir
  carrier dir
  ruling dir
  witnessFields dir
  refusalOrder dir
  history dir
  boundAtCommit dir
  boundInPreflight dir
  refreshAfterSpend dir
  unboundAfterCommit dir
  refusedThenLocked dir
  holdStart dir
  resendWorkers dir
  alternateCapacity dir
  if hold then heldBody dir else IO.println "S25 ingress fixtures passed"
  return 0

/-- Serves until it is killed, and answers each line on its input with the number of relays sent, once
    none is left. A connection wipes
    its copies before its reply, and the last sending worker ends after it has wiped the payload. -/
def listen (directory endpoint : String) : IO UInt32 := do
  let sent ← IO.mkRef 0
  let service ← fixture (System.FilePath.mk directory) (sendRelay := sent.modify (· + 1))
  let socket ← Server.bind endpoint
  socket.listen 32
  let _ ← IO.asTask (prio := .dedicated) do
    let input ← IO.getStdin
    let output ← IO.getStdout
    while !(← input.getLine).isEmpty do
      while !(← service.resends.atomically get).workers.isEmpty do IO.sleep 10
      output.putStrLn s!"IDLE {← sent.get}"
      output.flush
  let reads ← S25Http.create service.shared
  Server.serveWith socket (service.handlers reads)
  return 0

/-- The installed relay transport against a loopback peer. In `poison` mode the
    latch is published just before the fence reads it, so no byte may leave. In `silent`
    mode another peer takes connections at both its endpoints and never answers. -/
def relayDispatch (directory endpoint mode : String) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  let wall ← IO.mkRef 1000
  let base ← fixture dir (source := some ⟨wall.get, IO.monoNanosNow, ← IO.monoNanosNow⟩)
  let members := base.identity.members.map (fun m => { m with peer.endpoints := [endpoint] })
  let members := if mode != "silent" then members else
    match members, endpoint.splitOn "," with
    | [m], [silent, live] =>
      [{ m with peer := { m.peer with id := 0, endpoints := [silent, silent] } },
       { m with peer.endpoints := [live] }]
    | _, _ => []
  let identity := { base.identity with members }
  let limits : Configuration.Channel := {
    id := 1, nodes := [], expectedManifestHash := "", maxMsgBytes := 1048576, maxActiveCandidates := 16
    maxCandidateStoreBytes := 1048576, perPeerQuotaPerMin := 10, maxConcurrentRequests := 2
    maxResponseBytes := 65536, perSendDeadline := if mode == "silent" then 2 else 5 }
  let key ← scalar 12
  let attempts ← IO.mkRef 0
  let answered ← IO.mkRef false
  let relay : S25Ingress.Send := fun link peer encoded deadline live fence => do
    let dial : Http.Linker := fun target deadline => do
      let count ← attempts.modifyGet (fun n => (n, n + 1))
      if (mode == "recover" && count == 0) || (mode == "expire" && count > 0) then return none
      link target deadline
    let answer ← S25Runtime.relaySend identity key base.shared.clock limits none dial peer encoded deadline live fun write => do
      if mode == "poison" then base.shared.poisonLatch
      fence write
    if peer == 2 then answered.set true
    return answer
  let service := { base with
    localConfig := { base.localConfig with send := relay }
    maxResponseMs := if mode == "silent" then 3000 else base.maxResponseMs }
  let reply ← send service dir "normal.json"
  if mode == "silent" && reply.status == 408 then
    service.shared.poisonLatch -- ends the re-sends, which would hold process exit
    throw (IO.userError "S25 silent peer outlasted the /sign response deadline")
  accepted reply
  if mode == "expire" then
    -- The busy peer answers the first send before the clock passes the Carrier's expiry.
    for _ in [:500] do
      unless ← answered.get do IO.sleep 10
    let queued ← snapshot service
    check (!queued.effectJournal.relays.isEmpty) "S25 relay dropped the busy reservation"
    let late := { S25Clock.noInput with rawWall := 1201, nowEff := 1201 }
    let pruned := S25State.pruneStep service.shared.config queued late
    check (pruned.state.effectJournal.queueBytes == queued.effectJournal.queueBytes)
      "S25 prune recycled outbox space before the relay worker wiped it"
    wall.set 1201
    let mut remaining := 40
    while !(← snapshot service).effectJournal.relays.isEmpty && remaining > 0 do
      IO.sleep 100
      remaining := remaining - 1
    let retired := (← snapshot service).effectJournal.relays.isEmpty
    unless retired do service.shared.poisonLatch
    check retired "S25 unreachable relay retained its expired reservation"
  let stdout ← IO.getStdout
  stdout.putStrLn "READY"
  stdout.flush
  let _ ← (← IO.getStdin).getLine
  if mode == "silent" then
    -- The silent peer's row waits for its next attempt. Poison must end it and its worker.
    check (!(← service.resends.atomically get).rows.isEmpty) "S25 relay dropped the silent peer's Carrier"
    service.shared.poisonLatch
    let mut remaining := 50
    while !(← service.resends.atomically get).workers.isEmpty && remaining > 0 do
      IO.sleep 100
      remaining := remaining - 1
    let left ← service.resends.atomically get
    check (left.rows.isEmpty && left.workers.isEmpty) "S25 poison left a Carrier with its re-send worker"
  return 0

/-- The relay and partial transports' reply path: classify one peer reply, then
    hold the process for a heap scan. -/
def replyHeap (endpoint : String) : IO UInt32 := do
  let reply ← (Http.postChannel endpoint "e30=".toUTF8 65536 2000
    (fun status body => pure (Sender.Reply.classify status body)) .allow).run
  let stdout ← IO.getStdout
  stdout.putStrLn (match reply with
    | .ok (.rejected _) => "rejected"
    | .ok .transport | .error _ => "transport"
    | _ => "other")
  stdout.flush
  IO.sleep 30000
  return 0

end Tests.NodeTest.S25Ingress
