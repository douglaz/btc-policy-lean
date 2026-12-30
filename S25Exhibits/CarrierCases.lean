prelude
import S25Exhibits.ControlCases

namespace S25.Exhibits

def signedAgain (req : SpendRequest) (sig : UInt8) : SpendRequest :=
  { req with auth := { req.auth with coordSig := [sig] } }

def relayAt (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (nonce : UInt8) (stamp : Nat) (req : SpendRequest) : StepResult :=
  Node.step cfg s env (.receiveRelay (channelHeader peer nonce stamp) (.spend req) (token nonce.toNat .channel))

def replyIs (result : StepResult) (status : Nat) (reply : PublicReply) : Bool :=
  result.obs.status == status && result.obs.body == .reply reply

def beginLocal (cfg : Config) (req : SpendRequest) (t : SpendToken) : StepResult :=
  let env := timeEnv 100 5
  let held := Node.step cfg (Node.initial cfg) env (.acquireSpendToken t)
  Node.step cfg held.state env (.rulingSpend t req .begin)

def rulingOwnerHandoff : Bool :=
  let cfg := config false
  let owner := token 40
  let inFlight := beginLocal cfg spend owner
  let before := timeEnv 105 10
  let waiting := relayAt cfg inFlight.state before 2 41 105 spend
  let wrong := Node.step cfg waiting.state before (.rulingSpend (token 41) spend .finish)
  let finish := Node.step cfg wrong.state before (.rulingSpend owner spend .finish)
  let terminal := Node.step cfg inFlight.state (timeEnv 145 55) (.rulingSpend owner spend .finish)
  let unwind := Node.step cfg inFlight.state before (.rulingSpend owner spend .unwind)
  let pruned := Node.step cfg inFlight.state (timeEnv 151 55) .prunePass
  let tombstone := fun (s : NodeState) =>
    s.intents.any (fun i => i.retired && !i.committed && !i.ruling && i.deadlineMono == 55) &&
    s.nonceLog.any (fun n => n.monoDeadline == some 55 && n.owner.isNone) &&
    s.candidates.isEmpty && s.inFlightTokens.isEmpty
  inFlight.state.nonceLog.any (fun n => n.owner == some owner && n.monoDeadline == some 55) &&
  replyIs waiting 429 (.rateLimited 1) && waiting.state.alternateWork.isNone &&
  pruned.state.intents.any (fun i => i.ruling && !i.retired) &&
  wrong.state.intents == waiting.state.intents && wrong.state.nonceLog == waiting.state.nonceLog &&
  finish.state.intents.any (fun i => !i.ruling && !i.retired && i.holders == [1] && i.deadlineMono == 55) &&
  finish.state.candidates.length == 2 && finish.state.inFlightTokens.isEmpty &&
  tombstone terminal.state && tombstone unwind.state

def rulingFanoutReservation : Bool :=
  let cost := NodeState.relayCost (config false) (.spend spend)
  let cfg := config false { outboxBytes := cost }
  let owner := token 40
  let started := beginLocal cfg spend owner
  let env := { timeEnv 105 10 with transport := .retry }
  let other := { spend with auth := { spend.auth with nonce := [42] } }
  let second := { token 42 with permit := 1 }
  let held := Node.step cfg started.state env (.acquireSpendToken second)
  let blocked := Node.step cfg held.state env (.ingressSpend second other)
  let finished := Node.step cfg blocked.state env (.rulingSpend owner spend .finish)
  let unwound := Node.step cfg blocked.state env (.rulingSpend owner spend .unwind)
  started.state.reservedRelayBytes == cost &&
  blocked.state.nonceLog.any (fun n => n.key == other.auth.nonce) &&
  blocked.state.intents == started.state.intents && blocked.effects.isEmpty &&
  finished.state.reservedRelayBytes == 0 && finished.state.effectJournal.queueBytes == cost &&
  finished.state.candidates.length == 2 &&
  unwound.state.reservedRelayBytes == 0 && unwound.state.effectJournal.queueBytes == 0

def alternateDecision : Bool :=
  let alt := signedAgain spend 32
  let run := fun (swapped : Bool) =>
    let cfg := config swapped
    let opened := (directSpend cfg (timeEnv 100 5) spend).state
    let exact := relayAt cfg opened (timeEnv 104 9) 2 46 104 spend
    let claimed := relayAt cfg exact.state (timeEnv 105 10) 3 47 105 alt
    let done := claimed.state.alternateWork.map (fun work =>
      Node.step cfg claimed.state (timeEnv 106 11) (.completeAlternate work.claim false))
    (claimed, done)
  let (l, ldone) := run false
  let (r, rdone) := run true
  replyIs l 429 (.rateLimited 1) && l.obs == r.obs &&
  (match ldone, rdone with
  | some normal, some duress =>
    let after := relayAt (config true) duress.state (timeEnv 108 13) 3 48 108 alt
    normal.obs == duress.obs && replyIs normal 200 .ok &&
    normal.state.ratchet == 106 && duress.state.ratchet == 106 &&
    !normal.state.armed && duress.state.armed && duress.state.overlayDeadline == 117 &&
    normal.state.candidates.all Candidate.opened && duress.state.candidates.all Candidate.opened &&
    duress.state.selectedSlots.any (fun slot => slot.duress && slot.windowClose == 125) &&
    duress.state.intents.any (fun i => i.retired && i.committed && i.alternates.isEmpty &&
      i.holders == [1, 2, 3] && i.deadlineMono == 55) &&
    after.state.ratchet == duress.state.ratchet && after.state.intents == duress.state.intents
  | _, _ => false)

def alternateCapacity : Bool :=
  let cfg := config false
  let env := timeEnv 101 6
  let s := (directSpend cfg (timeEnv 100 5) spend).state
  let start := relayAt cfg s env 2 51 101 (signedAgain spend 32)
  let repeatClaim := relayAt cfg start.state env 2 52 101 (signedAgain spend 32)
  let other := relayAt cfg repeatClaim.state env 3 53 101 (signedAgain spend 33)
  replyIs start 429 (.rateLimited 1) && replyIs repeatClaim 429 (.rateLimited 1) &&
  replyIs other 429 (.rateLimited 1) &&
  start.state.alternateWork.isSome && other.state.alternateWork == start.state.alternateWork &&
  repeatClaim.state.intents == start.state.intents && other.state.intents == start.state.intents &&
  other.effects.isEmpty

def outerStaleReceipt : Bool :=
  let cfg := config true
  let initial := (directSpend cfg (timeEnv 100 5) spend).state
  let excursion := { timeEnv 151 10 with chanHighWater := 450 }
  let stale := relayAt cfg initial excursion 2 55 100 spend
  let expired := relayAt cfg stale.state { excursion with nowMono := 55 } 2 56 100 spend
  let latched := relayAt cfg { stale.state with coordHighWater := 150 } excursion 2 57 100 spend
  let pruned := Node.step cfg stale.state { excursion with nowMono := 55 } .prunePass
  replyIs stale 429 (.rateLimited 30) && replyIs expired 400 (.rejected .STALE_TIMESTAMP) &&
  replyIs latched 400 (.rejected .STALE_TIMESTAMP) &&
  stale.state.channelReplay.isEmpty && stale.state.intents == initial.intents &&
  stale.state.chanHighWater == 450 && stale.effects.isEmpty && !stale.state.armed &&
  pruned.state.intents.any (fun i => i.retired && i.deadlineMono == 55)

def outerPendingClaim : Bool :=
  let cfg := config true
  let req := signedAgain spend 32
  let initial := (directSpend cfg (timeEnv 100 5) spend).state
  let excursion := { timeEnv 151 10 with chanHighWater := 450 }
  let pending := relayAt cfg initial excursion 2 60 100 req
  match pending.state.alternateWork with
  | none => false
  | some work =>
    let wallPrune := Node.step cfg pending.state excursion .prunePass
    let wrong := Node.step cfg pending.state excursion
      (.completeAlternate { work.claim with marker := work.claim.marker + 1 } true)
    let unwound := Node.step cfg pending.state excursion (.completeAlternate work.claim true)
    let reclaimed := relayAt cfg unwound.state excursion 2 60 100 req
    let oldExit := Node.step cfg reclaimed.state excursion (.completeAlternate work.claim true)
    let settled := Node.step cfg pending.state excursion (.completeAlternate work.claim false)
    let terminal := Node.step cfg pending.state { excursion with nowMono := 55 } (.completeAlternate work.claim false)
    let repaired := relayAt cfg settled.state (timeEnv 105 11) 2 61 150 req
    let unfresh := relayAt cfg settled.state (timeEnv 105 11) 2 62 149 req
    replyIs pending 429 (.rateLimited 1) && replyIs settled 429 (.rateLimited 30) &&
    pending.state.intents.any (fun i =>
      i.alternate 2 == some (.pending work.claim.receipt.signatureTag work.claim.marker)) &&
    wallPrune.state.intents == pending.state.intents &&
    wrong.state.alternateWork == pending.state.alternateWork && wrong.state.intents == pending.state.intents &&
    reclaimed.state.alternateWork.isSome && oldExit.state == reclaimed.state &&
    replyIs terminal 400 (.rejected .STALE_TIMESTAMP) && terminal.state.intents == pending.state.intents &&
    terminal.state.alternateWork.isNone &&
    settled.state.intents.any (fun i =>
      i.alternate 2 == some (.resolved work.claim.receipt.signatureTag) && i.holders == [1]) &&
    !settled.state.armed && settled.effects.isEmpty && settled.state.nonceLog == initial.nonceLog &&
    replyIs unfresh 429 (.rateLimited 30) && unfresh.state.channelReplay.isEmpty &&
    replyIs repaired 200 .ok && repaired.state.chanHighWater == 450 &&
    repaired.state.intents.any (fun i => i.holders == [1, 2] && i.deadlineMono == 55)

def alternateAllowance : Bool :=
  let cfg := config false
  let env := timeEnv 105 10
  let initial := (directSpend cfg (timeEnv 100 5) spend).state
  let alt := signedAgain spend 32
  let wrong := { alt with pin := [8] }
  let pending := relayAt cfg initial env 2 66 105 wrong
  match pending.state.alternateWork with
  | none => false
  | some work =>
    let unwind := Node.step cfg pending.state env (.completeAlternate work.claim true)
    let spent := Node.step cfg pending.state env (.completeAlternate work.claim false)
    let unfamiliar := relayAt cfg spent.state env 2 67 105 (signedAgain spend 33)
    let fresh := relayAt cfg unwind.state env 2 68 105 alt
    let exact := relayAt cfg unfamiliar.state env 2 69 105 spend
    unwind.state.intents.any (fun i => (i.alternate 2).isNone) && fresh.state.alternateWork.isSome &&
    spent.state.intents.any (fun i => i.alternate 2 == some .spent && i.holders == [1]) &&
    replyIs unfamiliar 200 .ok && unfamiliar.state.alternateWork.isNone &&
    replyIs exact 200 .ok && exact.state.intents.any (fun i => i.holders == [1, 2])

end S25.Exhibits

namespace S25.Exhibits

def signFramingAndSighash : Bool :=
  let env := timeEnv 100 5
  let malformed := { spend with escape := { spend.escape with userSigs := [[99, 1, 2, 2]] } }
  let both := fun swapped =>
    let cfg := config swapped
    let saturation := directSpend cfg { env with framing := .saturated } spend
    let sighash := directSpend cfg env malformed
    (saturation, sighash)
  let (sat, wrong) := both false
  let (satTwin, wrongTwin) := both true
  sat.obs == satTwin.obs && wrong.obs == wrongTwin.obs &&
  replyIs sat 429 (.error .saturated (some "sign capacity exhausted")) &&
  replyIs wrong 200 (.refused ⟨.BAD_SIGHASH, "escape:user_signature", "validation failed", none⟩) &&
  wrong.state.candidates.isEmpty

def channelHeaderPrecedence : Bool :=
  let cfg := config false
  let owner := token 83 .channel
  let env := timeEnv 100 5
  let initial := Node.initial cfg
  let held := Node.step cfg initial env (.acquireSpendToken owner)
  let poisoned := Node.step cfg held.state env .poisonLatch
  let action := Action.receiveRelay (channelHeader 2 83 100) (.spend spend) owner
  let run framing := Node.step cfg poisoned.state { env with framing } action
  let invalid := run .invalidHeader
  let headerTimeout := run .headerTimeout
  let bodyTimeout := run .timeout
  let stale := Node.step cfg held.state env (.receiveRelay (channelHeader 2 84 161) (.spend spend) owner)
  replyIs invalid 400 (.error .headerFraming) &&
  replyIs headerTimeout 408 .timeout &&
  replyIs bodyTimeout 500 (.error .integrity (some "channel task failed unexpectedly")) &&
  replyIs stale 400 (.rejected .STALE_TIMESTAMP) &&
  [invalid, headerTimeout, bodyTimeout, stale].all (fun result => result.state.inFlightTokens.isEmpty)

def channelReplayWindow : Bool :=
  let cfg := config false { nonceSlots := 1 }
  let header := channelHeader 2 85 100
  let initial := Node.initial cfg
  let run (s : NodeState) env h := Node.step cfg s env (.receiveRelay h (.spend spend) (token 85 .channel))
  let first := run initial (timeEnv 100 5) header
  let second := run first.state (timeEnv 101 6) (channelHeader 2 86 101)
  let atBoundary := run second.state (timeEnv 400 7) { header with quotaRetry := some 7 }
  let expired := run atBoundary.state (timeEnv 401 8) { header with sentAt := 401 }
  second.state.channelReplay.length == 2 &&
  replyIs atBoundary 400 (.rejected .REPLAYED_NONCE) &&
  replyIs expired 200 .ok &&
  expired.state.channelReplay.length == 2

def refusalFaultPrecedence : Bool :=
  let cfg := config false
  let env := timeEnv 100 5
  let noOutput := { spend with hot := member [firstCoin] [] 20 }
  let noMap := { spend with hot := { spend.hot with outputMapsOk := false } }
  let unsigned := { noOutput with hot := { noOutput.hot with userSigs := [[]] } }
  -- A signer that signs over no value does not get its signature read as one over the coin's.
  let blank := { spend with hot := { member [{ firstCoin with amount := 0 }] spend.hot.tx.outputs 1 with
    missingWitness := [0] } }
  let otherAmount := { spend with hot := { spend.hot with facts := [{ firstCoin with amount := 1001 }] } }
  let unverified := fun (req : SpendRequest) =>
    let result := directSpend cfg env req
    replyIs result 200 (.refused (Refusal.signView .userSignature)) &&
      result.state.retainedHistory.evaluated.isEmpty && result.state.replayKeys.isEmpty
  let twoMissing := { member [firstCoin, nextCoin] spend.hot.tx.outputs 1 with missingWitness := [0, 1] }
  let foreign := { firstCoin with script := [255] }
  let mismatch := { spend with hot := member [foreign] spend.hot.tx.outputs 21 }
  let structureError := .refused (Refusal.signView .txShape)
  replyIs (directSpend cfg env noOutput) 200 structureError &&
  replyIs (directSpend cfg env noMap) 200 structureError &&
  [unsigned, blank, otherAmount].all unverified &&
  Refusal.signView .missingWitness false (twoMissing.faults cfg.policy env.preflight .spend .missingWitness) ==
    ⟨.PSBT_INCONSISTENT, "psbt_consistency", "validation failed",
      some ⟨.spend, [.input 0 .PSBT_INCONSISTENT, .input 1 .PSBT_INCONSISTENT], false⟩⟩ &&
  replyIs (directSpend cfg env mismatch) 200
    (.refused ⟨.PSBT_INCONSISTENT, "prevout_ground_truth", "validation failed",
      some ⟨.spend, [.input 0 .PSBT_INCONSISTENT], false⟩⟩)

def decodedPolicyRefusalReplay : Bool :=
  let cfg := config false
  let env := timeEnv 100 5
  let req := { spend with hot := { member [firstCoin] [out [255] 900] 20 with changeHints := [0] } }
  let budget := spending 3 7 900
  let refused := directSpend cfg env req
  let overBudget := directSpend cfg env budget
  let retryEnv := { timeEnv 101 6 with preflight := {} }
  let replay (s : NodeState) req :=
    let held := Node.step cfg s retryEnv (.acquireSpendToken (token 87))
    Node.step cfg held.state retryEnv (.ingressSpend (token 87) (sameBytesNewNonce req 87))
  let again := replay refused.state req
  let budgetAgain := replay overBudget.state budget
  let expected : SignRefusal := ⟨.CHANGE_NOT_DERIVABLE, "verified_change", "validation failed",
    some ⟨.spend, [.output 0 .CHANGE_NOT_DERIVABLE], false⟩⟩
  replyIs refused 200 (.refused expected) && replyIs again 200 (.refused expected) &&
  refused.state.replayKeys.any (fun record => record.reply == .decodedRefusal expected) &&
  again.state.replayKeys == refused.state.replayKeys && again.effects.isEmpty &&
  overBudget.state.replayKeys.isEmpty &&
  replyIs budgetAgain 200 (.refused ⟨.PSBT_INCONSISTENT, "prevout_ground_truth", "validation failed", none⟩)

/-- `SPN-23`: the pair is looked up once, at gate 12. One that another Carrier had accepted while this Carrier's
PIN was being checked is bound, and gate 14's refusal stages it. One registered after gate 12 is not. -/
def bindsAtCommit : Bool :=
  let cfg := config false
  let owner := token 40
  let env := timeEnv 100 5
  let inFlight := (beginLocal cfg spend owner).state
  let accept (s : NodeState) :=
    let second := { token 42 with permit := 1 }
    let held := Node.step cfg s env (.acquireSpendToken second)
    (Node.step cfg held.state env (.ingressSpend second (sameBytesNewNonce spend 42))).state
  let gate12 (s : NodeState) := s.bindRuling cfg owner spend (cfg.crypto.signatureTag spend.auth.coordSig)
    (cfg.crypto.carrierHash spend) .normal
  let bound (s : NodeState) :=
    let last := (Node.step cfg s { env with pinBudgetOk := false } (.rulingSpend owner spend .finish)).state
    (last.intents.find? (fun i => i.nonceKey == spend.auth.nonce)).bind HolderIntent.boundPair
  bound (gate12 (accept inFlight)) == some (hotId, escapeId) && bound (gate12 inFlight) == none &&
    bound (accept (gate12 inFlight)) == none

/-- `SPN-5`, `SPN-18`: a request that gate 13 or 14 refused under the commit hold keeps that answer and stages,
also when the node locks down before the finish step. One that passed them meets gate 15, also when another
admission raised the high water since, and one that met the Lockdown under the commit hold met gate 11. -/
def refusedBeforeLockdown : Bool :=
  let cfg := config false
  let owner := token 40
  let commit := { timeEnv 100 5 with committed := some none }
  let wrongPin := { spend with pin := [9] }
  let finish (req : SpendRequest) (env : StepEnv) (reason : Refusal) (stages : Bool) (water := 0) :=
    let locked := { (beginLocal cfg req owner).state with lockedDown := true, coordHighWater := water }
    let last := Node.step cfg locked env (.rulingSpend owner req .finish)
    replyIs last 200 (.refused reason.signView) && last.effects.isEmpty == !stages &&
      last.state.intents.all (fun i => i.retired == !stages && (i.holders == [1]) == stages)
  finish wrongPin commit .pin true && finish spend { commit with pinBudgetOk := false } .pinBudget true &&
    finish spend { timeEnv 147 6 with committed := some (some .horizon) } .horizon true &&
    finish spend commit .lockdown false && finish spend commit .lockdown false (water := 147) &&
    finish wrongPin (timeEnv 100 5) .lockdown false

/-- `NCH-29`, `DUR-5`: Lockdown admits nothing new, and the receipts of a Carrier staged before it still
count. A refused Carrier of the other PIN arms the node without opening the pair, the cutoff latches, and
the third holder of the first Carrier then opens it, also through an alternate signature. The Escape
becomes eligible and Hot does not, the replies are the same under either PIN, and the outer-stale path
stays closed (`NCH-37`). A derivation which that path claimed before the latch counts nothing when it ends
after it, but keeps its result, so the same signature then counts in a fresh receipt (`NCH-39`, `NCH-42`). -/
def countsInLockdown : Bool :=
  let run := fun (swapped : Bool) =>
    let cfg := config swapped
    let late := { sameBytesNewNonce spend 52 with pin := [8] }
    let first := relayAt cfg (directSpend cfg (timeEnv 100 5) spend).state (timeEnv 103 8) 2 46 103 spend
    let refused := relayAt cfg first.state { timeEnv 104 9 with pinBudgetOk := false } 2 47 104 late
    let armed := relayAt cfg refused.state (timeEnv 105 10) 3 48 105 late
    let cutoff := timeEnv armed.state.overlayDeadline (armed.state.overlayDeadline - 95)
    let locked := (Node.step cfg armed.state cutoff .deadlineTick).state
    let receive := fun (s : NodeState) (nonce : UInt8) (req : SpendRequest) =>
      relayAt cfg s cutoff 3 nonce cutoff.rawWall req
    let last := receive locked 49 spend
    let claimed := receive locked 50 (signedAgain spend 32)
    let resolved := claimed.state.alternateWork.map (fun work =>
      Node.step cfg claimed.state cutoff (.completeAlternate work.claim false))
    let stale := relayAt cfg locked { cutoff with chanHighWater := 450 } 3 51 100 spend
    let fresh := receive locked 53 (sameBytesNewNonce spend 54)
    let poisoned := receive { locked with poisoned := true } 55 spend
    let outer := relayAt cfg armed.state { timeEnv 105 10 with chanHighWater := 450 } 3 56 100 (signedAgain spend 32)
    let latched := (Node.step cfg outer.state cutoff .deadlineTick).state
    let ended := latched.alternateWork.map (fun work =>
      Node.step cfg latched cutoff (.completeAlternate work.claim false))
    let retried := ended.map (fun r => relayAt cfg r.state cutoff 3 57 150 (signedAgain spend 32))
    let opens := fun (r : StepResult) =>
      replyIs r 200 .ok && r.state.lockedDown && r.state.candidates.all (fun c =>
        c.opened && c.eligible cfg r.state cutoff == (c.role == .escape)) &&
      r.state.intents.any (fun i => i.committed && i.holders == [1, 2, 3] && i.nonceKey == spend.auth.nonce)
    let held := locked.lockedDown && locked.armed && locked.candidates.length == 2 &&
      locked.candidates.all (!·.opened)
    let closed := replyIs stale 400 (.rejected .STALE_TIMESTAMP) && stale.state.candidates.all (!·.opened) &&
      fresh.state.nonceLog == locked.nonceLog && fresh.state.intents == locked.intents && fresh.effects.isEmpty &&
      poisoned.state.intents == locked.intents && poisoned.effects.isEmpty
    let kept := replyIs outer 429 (.rateLimited 1) && latched.lockedDown && retried.any opens &&
      ended.any (fun r => replyIs r 400 (.rejected .STALE_TIMESTAMP) && r.state.candidates.all (!·.opened) &&
        r.state.intents.any (fun i => i.nonceKey == spend.auth.nonce && i.holders == [1, 2]))
    (held && opens last && replyIs claimed 429 (.rateLimited 1) && resolved.any opens && closed && kept,
      [last.obs, claimed.obs, stale.obs, fresh.obs, outer.obs] ++
        ([resolved, ended, retried].filterMap id).map (·.obs))
  (run false).1 && (run true).1 && (run false).2 == (run true).2

/-- `SPN-23`: the pair of a Spend whose refusal gate 20 would replay is bound at gate 12, also when the
refusal was recorded with another Escape. -/
def bindsRefusedSpend : Bool :=
  let cfg := config false
  let costly := { spend with hot := member [firstCoin] [out hotScript 100] 1 }
  let other := { sameBytesNewNonce costly 52 with escape := member [firstCoin] [out escapeScript 960] 9 }
  let wrong := { chain with prevouts := [⟨coin 10 999, some 80⟩] }
  let send (s : NodeState) (env : StepEnv) (req : SpendRequest) :=
    (Node.step cfg (Node.step cfg s env (.acquireSpendToken (token 100))).state env (.ingressSpend (token 100) req)).state
  let evaluated := send (Node.initial cfg) (timeEnv 100 5 wrong) costly
  let recorded := send evaluated (timeEnv 100 5) other
  let again := send recorded { timeEnv 100 5 with pinBudgetOk := false } (sameBytesNewNonce costly 53)
  evaluated.replayKeys.isEmpty && recorded.replayKeys.length == 1 &&
    (again.intents.find? (fun i => i.nonceKey == [53])).bind HolderIntent.boundPair ==
      some (hotId costly, escapeId costly)

/-- `SPN-43`, `WTC-25`: with its input spent in the mempool by the resident Refresh, whose candidate
the registry still holds, a Refresh is accepted at a higher fee than the resident's. A lower fee, or a
spender this node never accepted, is refused. -/
def refreshReplacement : Bool :=
  let cfg := config false
  let first := Node.step cfg (Node.initial cfg) (timeEnv 100 5) (.ingressRefresh (refresh 50))
  let paying (fee : Nat) : RefreshRequest := ⟨auth 51 150, member [nextCoin] [out vaultScript (1000 - fee)] 51⟩
  let over (spender : Option Digest) (req : RefreshRequest) := Node.step cfg first.state
    (timeEnv 101 6 { chain with unconfirmedClaims := [nextCoin.point], allowedReplacement := spender }) (.ingressRefresh req)
  let resident := some (txnId (refresh 50).refresh.tx)
  let refused (result : StepResult) := result.state.candidates == first.state.candidates &&
    result.obs.body == .reply (.refused (Refusal.signView .replacement false
      (some ⟨.refresh, [.input 0 .UNKNOWN_INPUT], false⟩)))
  first.state.candidates.length == 1 && (over resident (paying 60)).state.candidates.length == 2 &&
    refused (over resident (paying 40)) && refused (over none (paying 60)) && refused (over (some 1) (paying 60))

end S25.Exhibits
