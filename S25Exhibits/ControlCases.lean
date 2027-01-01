prelude
import S25Exhibits.Boundaries

namespace S25.Exhibits

def frozenRefreshBlind : Bool :=
  let limits : Limits := { candidates := 3 }
  let world := refreshCapacityWorld true
  let cfg := federation true limits
  let tried := tryAction cfg world 1 (timeEnv 106 36) (.ingressRefresh (refresh 18))
  match lastBody tried with
  | some (.reply (.accepted _ none _ _)) => true
  | _ => false

def tickWithoutBackend : Bool :=
  let cfg := federation true
  let world := openSpend cfg
  let latched := latchAtCutoff cfg world
  (stateAt world).armed && !(stateAt world).lockedDown &&
    (stateAt world).overlayDeadline == 117 && (stateAt latched).lockedDown

def stickyLockdown : Bool :=
  let cfg := federation true
  let world := latchAtCutoff cfg (openSpend cfg)
  let rollback := tryAction cfg world 1 (timeEnv 106 23) .deadlineTick
  (stateAt world).lockedDown && (stateAt rollback).lockedDown && rollback.crossedCutoff

def unarmedTickSafe : Bool :=
  let cfg := federation false
  let world := openSpend cfg
  let due := tryAction cfg world 1 (timeEnv 130 35) .deadlineTick
  !(stateAt world).armed && !(stateAt due).lockedDown

def closedSpendAtMaturity : Federation := stageSpend (federation false)

def closedQuorumPremises : Bool :=
  let reached := closedSpendAtMaturity
  [1, 2, 3].all (fun n => (Candidate.find (stateAt reached n) hotId).any (fun c =>
    !c.opened && c.holdMature config 25 && c.fireAt == 120 && (chain.matches c.checked.inputFacts)))

def closedQuorumDenied : Bool :=
  let cfg := federation false
  let post := [1, 2, 3].foldl (fun w node =>
    tryAction cfg w node (timeEnv 120 25) (.authorizePartial hotId .localWitness)) closedSpendAtMaturity
  post.exposedAuthority.length < policy.threshold

def refusedExactPair : Federation :=
  let cfg := federation false
  let req := { (sameBytesNewNonce spend 30) with pin := [8] }
  let budget := { timeEnv 101 6 with pinBudgetOk := false }
  let refused := stageAll cfg (stageSpend cfg) budget req
  held cfg refused 1 2 3 (timeEnv 105 10) req

def refusedPairPremises : Bool :=
  let world := refusedExactPair
  (stateAt world).armed &&
    (stateAt world).intents.any (fun i =>
      i.nonceKey == [30] && i.committed && i.boundPair == some (hotId, escapeId) && !i.localAccepted) &&
    (Candidate.find (stateAt world) hotId).isSome

def refusedNeverOpens : Bool :=
  (Candidate.find (stateAt refusedExactPair) hotId).any (fun c => !c.opened) &&
    (Candidate.find (stateAt refusedExactPair) escapeId).any (fun c => !c.opened)

def uncheckedGroundingDenied : Bool :=
  let cfg := federation false
  let initial := Federation.initial cfg
  let missing := timeEnv 100 5 { chain with prevouts := [], watched := [] }
  let staged := stageAll cfg initial missing spend
  let one := held cfg staged 1 2 3 (timeEnv 105 10) spend
  let two := held cfg one 2 1 3 (timeEnv 105 10) spend
  let three := held cfg two 3 1 2 (timeEnv 105 10) spend
  let quorum := localQuorum cfg three hotId (timeEnv 120 25)
  quorum.exposedAuthority.length < policy.threshold

def wrongEscape : SpendRequest :=
  { spend with escape := member [firstCoin] [out hotScript 950] 2 }

def otherDestinationDenied : Bool :=
  let cfg := federation true
  let world := openSpend cfg wrongEscape
  -- Pass the Hot budget in the isolated class check, so it cannot mask that guard.
  let classPolicy := { policy with hotMaxTx := 1000 }
  let classConfig : Config :=
    ⟨classPolicy, ⟨1, 11⟩, {}, crypto true, by decide, by simp [classPolicy, policy, members]⟩
  (Candidate.find (stateAt world) (escapeId wrongEscape)).isNone &&
    (checkedMember classConfig 150 .escape wrongEscape.escape [⟨firstCoin, none⟩] [] matches .error .txClass)

def insufficientQuorumDenied : Bool :=
  let cfg := federation true
  let world := latchAtCutoff cfg (openSpend cfg)
  let state := stateAt world
  noHeldQuorum world escapeId &&
    ((Candidate.find state escapeId).bind (state.finalize config)).isNone

def restoredValueDenied : Bool :=
  let cfg := federation true
  let world := latchAtCutoff cfg (openSpend cfg)
  let env := timeEnv 117 22 { chain with watched := [firstCoin, nextCoin] }
  let attempt := authorizeAt cfg world 1 env escapeId .localWitness
  (stateAt attempt).effectJournal.rows.isEmpty

def rollbackRefundWorld : Federation :=
  let cfg := federation false
  let registered := openSpend cfg
  let later := tryAction cfg registered 1 (timeEnv 101 6) (.ingressRefresh (refresh 31 160))
  let malformed := refresh 32 200
  let overfull : RefreshRequest := { malformed with auth := { malformed.auth with shapeBytes := 2000000 } }
  let excursion := tryAction cfg later 1 (timeEnv 161 66) (.ingressRefresh overfull)
  tryAction cfg excursion 1 (timeEnv 150 67) .prunePass

def rollbackRefundPremises : Bool :=
  let state := stateAt rollbackRefundWorld
  state.coordHighWater == 160 && (Candidate.find state hotId).isNone &&
    lastBody rollbackRefundWorld == some (.reply .ok)

def rawClockRefund : Bool :=
  (stateAt rollbackRefundWorld).hotLedger.any (fun r => r.member == hotId && !r.exposed)

def laterLocalHold : Federation × StepEnv × Nat :=
  let cfg := federation false
  let initial := Federation.initial cfg
  let early := [2, 3, 4, 5].foldl (fun w node => doSpend cfg w node (timeEnv 100 5) spend) initial
  let staged := doSpend cfg early 1 (timeEnv 100 18) spend
  let w := held cfg staged 1 2 3 (timeEnv 105 19) spend
  let w := held cfg w 2 1 3 (timeEnv 105 19) spend
  let w := held cfg w 3 1 2 (timeEnv 105 19) spend
  let w := held cfg w 4 1 2 (timeEnv 105 19) spend
  let time := timeEnv 120 25
  let ready := [2, 3, 4].foldl (fun w n =>
    deliverShares cfg (sendShares cfg w hotId n 1 time) hotId n 1 time) w
  let env := withFinal ready hotId time
  let proposed := tryAction cfg ready 1 env (.proposeAssemble hotId)
  (proposed, env, (stateAt proposed).effectJournal.cursor)

def localHoldPremises : Bool :=
  let (world, env, id) := laterLocalHold
  (stateAt world).effectJournal.proposals.any (fun p => p.id == id) &&
    (Candidate.find (stateAt world) hotId).any (fun c => c.fireAt == env.nowEff &&
      c.reservedAt ≤ env.nowMono && !c.holdMature config env.nowMono && c.partials.length == 3)

def handoffChecksHold : Bool :=
  let (world, env, id) := laterLocalHold
  let tried := tryAction (federation false) world 1 env (.handoffEffect id)
  lastBody tried == some (.reply (.error .eligibility)) &&
    (stateAt tried).effectJournal.handoffs.isEmpty

def badUserWitnessDenied : Bool :=
  let cfg := federation false
  let request := { spend with hot := { spend.hot with userSigs := [[]] } }
  let world := openSpend cfg request
  let env := timeEnv 120 25
  let tried := tryAction cfg world 1 env (.authorizePartial hotId .localWitness)
  tried.exposedAuthority.isEmpty

def finalizedWitnessIdentity : Bool :=
  let world := remoteQuorum
  let s := stateAt world
  ((Candidate.find s hotId).bind (s.finalize config)).any (fun tx =>
    tx.userWitnesses == spend.hot.userSigs && tx.member.tx == spend.hot.tx)

def independentPendingSettlement : Bool :=
  let cfg := federation true
  let both := twoPairWorld true
  let env := timeEnv 126 31
  let collected := tryAction cfg both 1 env .prunePass
  let tx : VerifiedTx := ⟨spend.hot.tx, env.preflight.stamp, true, false⟩
  let settled := tryAction cfg collected 1 env (.observeSettlement tx)
  (stateAt collected).candidates.isEmpty && (stateAt collected).pendingLog.length == 2 &&
    (stateAt settled).pendingLog.length == 1 && (stateAt settled).hotLedger == (stateAt collected).hotLedger

def acceptedReplayUsesResidentCap : Bool :=
  let cfg := federation true
  let armed := openSpend cfg
  let replay := doSpend cfg armed 1 (timeEnv 119 24) (sameBytesNewNonce spend 33)
  lastBody replay == some (.reply (.accepted hotId (some escapeId) 120 100)) &&
    (Candidate.find (stateAt replay) hotId).any (fun c => c.fireAt == 120 && c.reservedAt == 5) &&
    (stateAt replay).overlayDeadline == 119 &&
    (stateAt replay).selectedSlots.all (fun slot => slot.windowClose == 127)

def retirementAndFault : Bool :=
  let cfg := federation true
  let world := latchAtCutoff cfg (openSpend cfg)
  let spender := txnId spend.hot.tx
  let cert : RetirementCertificate := ⟨escapeId, spender, 100, 200, 10, 19, 1, true⟩
  let v := { chain with activeAuthorized := [spender], retirementCertificates := [cert] }
  let retire := authorizeAt cfg world 1 (timeEnv 117 22 v) escapeId .localWitness
  let uncertain := tryAction cfg retire 1 (timeEnv 118 23 { chain with fresh := false, removedAnchors := [100] }) .prunePass
  let removed := tryAction cfg uncertain 1 (timeEnv 118 23 { chain with removedAnchors := [100] }) .prunePass
  let recovered := authorizeAt cfg removed 1 (timeEnv 119 24) escapeId .localWitness
  (stateAt retire).retainedHistory.retirementCertificates == [cert] &&
    lastBody retire == some (.reply (.error .evidence)) &&
    !(stateAt uncertain).retainedHistory.certificateFault &&
    (stateAt recovered).retainedHistory.certificateFault &&
    (stateAt recovered).effectJournal.rows.isEmpty && recovered.exposedAuthority.isEmpty &&
    (stateAt recovered).armed && (stateAt recovered).lockedDown

def ancestryChain : NodeState × ChainView × Digest :=
  let cfg := federation false
  let r1 := refresh 40 170
  let w1 := tryAction cfg (Federation.initial cfg) 1 (timeEnv 90 5) (.ingressRefresh r1)
  let first := coin (txnId r1.refresh.tx) 950
  let r2 : RefreshRequest := ⟨auth 41 170, member [first] [out vaultScript 900] 41⟩
  let view2 := { chain with prevouts := [⟨first, some 80⟩] }
  let w2 := tryAction cfg w1 1 (timeEnv 100 15 view2) (.ingressRefresh r2)
  let second := coin (txnId r2.refresh.tx) 900
  let r3 : SpendRequest := ⟨auth 42 175,
    member [second] [out hotScript 700, out vaultScript 150] 42,
    member [second] [out escapeScript 855] 43, [7]⟩
  let view3 := { chain with
    prevouts := [⟨second, some 80⟩]
    watched := [nextCoin, second]
    activeAuthorized := [txnId r1.refresh.tx, txnId r2.refresh.tx] }
  (stateAt (doSpend cfg w2 1 (timeEnv 110 25 view3) r3), view3, escapeId r3)

def exactAncestryCoverage : Bool :=
  let (state, view, id) := ancestryChain
  (Candidate.find state id).any (fun c =>
    let lineage := state.lineage .normative c.checked
    lineage.complete && lineage.ancestors.length == 2 && lineage.edges == 3 &&
      state.protectedValue c.checked view == some 900 &&
      state.protectedValue c.checked { view with activeAuthorized := [] } == some 1900)

/-- A selected Escape that shares the target's input with a different envelope. -/
def widerEscape : SpendRequest :=
  { auth := auth 23 150, pin := [7],
    hot := member [firstCoin, nextCoin] [out hotScript 800, out vaultScript 1150] 23,
    escape := member [firstCoin, nextCoin] [out escapeScript 1900] 24 }

/-- `DUR-22` work bounds: each walk is complete exactly at its ancestor and edge
    caps, and the sweep excludes the conflicting record exactly at its comparison
    ceiling. One below any bound the proof is uncertified and supplies no exclusion. -/
def lineageWorkBound : Bool :=
  let (state, view, id) := ancestryChain
  let ancestry := (Candidate.find state id).any (fun c =>
    let walk := fun (bounds : LineageBounds) => state.lineage bounds c.checked
    (walk ⟨2, 3, 0⟩).complete && !(walk ⟨1, 3, 0⟩).complete && !(walk ⟨2, 2, 0⟩).complete &&
      state.protectedValueWith ⟨2, 3, 0⟩ c.checked view == some 900 &&
      state.protectedValueWith ⟨1, 3, 0⟩ c.checked view == some 1900 &&
      state.protectedValueWith ⟨2, 2, 0⟩ c.checked view == some 1900)
  let cfg := federation false
  let staged := stageAll cfg (openSpend cfg) (timeEnv 106 11) widerEscape
  let pair := stateAt (held cfg staged 1 2 3 (timeEnv 107 12) widerEscape)
  let view := { chain with watched := [firstCoin] }
  let sweep := (Candidate.find pair escapeId).any (fun c =>
    pair.selectedMaterials.length == 2 &&
      pair.protectedValue c.checked view == some 1000 &&
      pair.protectedValueWith ⟨256, 16384, 2⟩ c.checked view == some 1000 &&
      pair.protectedValueWith ⟨256, 16384, 1⟩ c.checked view == some 2000 &&
      pair.protectedValueWith ⟨256, 1, 2⟩ c.checked view == some 2000)
  ancestry && sweep

def refundedCommitmentStaysRetired : Bool :=
  let cfg := federation false
  let world := openSpend cfg
  let pruned := tryAction cfg world 1 (timeEnv 151 26) .prunePass
  let retry := doSpend cfg pruned 1 (timeEnv 105 27) witnessRetry
  (stateAt pruned).hotLedger.isEmpty && (stateAt retry).hotLedger.isEmpty &&
    (stateAt retry).pendingLog.isEmpty && (stateAt retry).candidates.isEmpty &&
    lastBody retry == some (.reply (.refused (Refusal.signView .identity)))

def relayOutboxRetry : Bool :=
  let cfg := federation false { relayBytes := 4000 }
  let env := timeEnv 100 5
  let failed := doSpend cfg (Federation.initial cfg) 1 { env with transport := .retry } spend
  let blocked := doSpend cfg failed 1 env (sameBytesNewNonce spend 45)
  let failedAgain := tryAction cfg blocked 1 { env with transport := .retry } (.dispatchRelay spend.auth.nonce)
  let delivered := tryAction cfg failedAgain 1 env (.dispatchRelay spend.auth.nonce)
  let firstQueue := (stateAt failed).effectJournal.relays
  firstQueue.length == 1 && (stateAt failedAgain).effectJournal.relays == firstQueue &&
    lastBody blocked == some (.reply (.refused (Refusal.signView .outboxCapacity))) &&
    failed.inTransit.isEmpty && failedAgain.inTransit.isEmpty &&
    (stateAt failedAgain).intents.any (!·.relayReady) &&
    (stateAt delivered).intents.any (·.relayReady) &&
    (stateAt delivered).effectJournal.relays.isEmpty && delivered.inTransit.length == 4 &&
    delivered.inTransit.all (fun frame => frame.peer == 1 && carrier spend frame.carrier)

end S25.Exhibits

namespace S25.Exhibits

def directSpend (cfg : Config) (env : StepEnv) (req : SpendRequest) : StepResult :=
  let t := token 100
  let s := Node.step cfg (Node.initial cfg) env (.acquireSpendToken t)
  Node.step cfg s.state env (.ingressSpend t req)

def channelHeader (peer : NodeId) (nonce : UInt8) (stamp : Nat) : ChannelHeader :=
  { peer, authOk := true, nonce := nonce :: List.replicate 15 0, sentAt := stamp }

def refusalFaultPrefix : Bool :=
  let env := timeEnv 100 5
  let badOutput := out [255] 1
  let denied n :=
    { spend with escape := { member [firstCoin]
      (out escapeScript (950 - n) :: List.replicate n badOutput) 12 with changeHints := [1] } }
  let agrees n truncated :=
    let left := (directSpend (config false) env (denied n)).obs
    let right := (directSpend (config true) env (denied n)).obs
    let entries := .output 1 .CHANGE_NOT_DERIVABLE ::
      (List.range 31).map (fun i => .output (i + 2) .DEST_NOT_ALLOWED)
    left == right && left.status == 200 &&
      left.body == .reply (.refused ⟨.CHANGE_NOT_DERIVABLE, "escape:verified_change", "validation failed",
        some ⟨.escape, entries, truncated⟩⟩)
  agrees 32 false && agrees 33 true

def historyReservation : Bool :=
  let initial := Node.initial (config false)
  let env := timeEnv 100 5
  let key := spend.replayKey
  let cost := initial.evaluationFootprint (config false) key
  let cfg := config false { historyBytes := cost.bytes }
  let limited := config false { historyBytes := cost.bytes - 1 }
  let refused := directSpend limited env spend
  let backend := directSpend cfg { env with preflight := {} } spend
  let invalid := { spend with hot := { spend.hot with userSigs := [[]] } }
  let early := directSpend cfg env invalid
  let later := directSpend cfg env { spend with escape := { spend.escape with userSigs := [[]] } }
  let refusedReq := { spend with hot := member [firstCoin] [out [9] 950] 64 }
  let alternate := { sameBytesNewNonce refusedReq 65 with escape := { spend.escape with bytes := ⟨#[66]⟩ } }
  let firstCost := initial.evaluationFootprint cfg refusedReq.replayKey
  let cachedCfg := config false { historyBytes := firstCost.bytes + HistoryFootprint.selection.bytes }
  let first := directSpend cachedCfg env refusedReq
  let retry := fun config =>
    let owner := token 101
    let active := Node.step config first.state env (.acquireSpendToken owner)
    Node.step config active.state env (.ingressSpend owner alternate)
  let limitedRetry := retry cachedCfg
  let alternateCost := first.state.evaluationFootprint cfg alternate.replayKey
  let roomyRetry := retry (config false { historyBytes := firstCost.bytes + alternateCost.bytes })
  refused.obs.body == .reply (.refused (Refusal.signView .storeCapacity)) &&
    refused.state.intents.any (fun i => i.boundPair == some (hotId, escapeId)) &&
    backend.state.retainedHistory.evaluated.isEmpty && backend.state.replayKeys.isEmpty &&
    backend.state.selectedSlots.isEmpty && backend.state.inFlightTokens.isEmpty &&
    early.state.retainedHistory.evaluated.isEmpty && later.state.retainedHistory.evaluated.length == 1 &&
    first.state.replayKeys.length == 1 &&
    limitedRetry.obs.body == .reply (.refused (Refusal.signView .storeCapacity)) &&
    roomyRetry.obs.body == first.obs.body &&
    roomyRetry.state.retainedHistory == first.state.retainedHistory &&
    roomyRetry.state.replayKeys == first.state.replayKeys && roomyRetry.state.selectedSlots == first.state.selectedSlots

def replayIndexExpiry : Bool :=
  let cfg := config false
  let admitted := directSpend cfg (timeEnv 100 5) spend
  let atExpiry := Node.step cfg admitted.state (timeEnv spend.auth.expiry 60) .prunePass
  admitted.state.replayKeys.length == 1 && atExpiry.state.replayKeys.isEmpty &&
    atExpiry.state.retainedHistory == admitted.state.retainedHistory &&
    atExpiry.state.selectedSlots == admitted.state.selectedSlots

def refusalCapacityDetails : Bool :=
  let env := timeEnv 100 5
  let equal (limits : Limits) (expected : SignRefusal) :=
    let left := (directSpend (config false limits) env spend).obs
    let right := (directSpend (config true limits) env spend).obs
    left == right && left.status == 200 && left.body == .reply (.refused expected)
  equal { historySlots := 0 }
    ⟨.HISTORY_CAPACITY, "retained_history_capacity", "retained history reservation unavailable", none⟩ &&
  equal { relayBytes := 0 }
    ⟨.HISTORY_CAPACITY, "relay_outbox_capacity", "relay outbox reservation unavailable", none⟩

def channelRefusalDetails : Bool :=
  let env := timeEnv 100 5
  let header := channelHeader 2 80 100
  let agrees (env : StepEnv) header status body :=
    let action := Action.receiveRelay header (.spend spend) (token 80 .channel)
    let l := (Node.step (config false) (Node.initial (config false)) env action).obs
    let r := (Node.step (config true) (Node.initial (config true)) env action).obs
    l == r && l.status == status && l.body == .reply body
  agrees { env with framing := .saturated } header 429 (.rateLimited 1) &&
  agrees { env with framing := .timeout } header 429 (.rateLimited 1) &&
  agrees { env with framing := .oversized } header 400 (.rejected .OVERSIZED_BODY) &&
  agrees env { header with revision := 4, authOk := false } 400 (.rejected .BAD_PROTOCOL_VERSION) &&
  agrees env { header with canonical := false, revision := 4 } 400 (.rejected .MALFORMED_JSON) &&
  agrees env { header with payloadOk := false } 400 (.rejected .MALFORMED_PAYLOAD)

end S25.Exhibits

namespace S25.Exhibits

/-- The one-unit destination output of the fee-burning spends below. The fixture's dust relay
    feerate is zero, so one unit is above its dust threshold. -/
def burnOutflow : Nat := 1

/-- A Hot spend that pays a dust destination and gives a tenth of its input to the miner. -/
def feeBurn (nonce : UInt8) (source : InputFact) : SpendRequest :=
  let fee := source.amount / 10
  { auth := auth nonce 150, pin := [7],
    hot := member [source] [out hotScript burnOutflow, out vaultScript (source.amount - fee - burnOutflow)] nonce,
    escape := member [source] [out escapeScript (source.amount - source.amount / 20)] (nonce + 1) }

def feeBurnCoins : List InputFact := [coin 30 9000, coin 31 8000, coin 32 8000, coin 33 8000]

def feeBurnEnv : StepEnv :=
  timeEnv 100 5 { chain with prevouts := feeBurnCoins.map (fun fact => ⟨fact, some 80⟩) }

/-- One dust-destination spend whose fee alone passes the per-transaction cap. Its outflow is
    one unit, and it is refused `HOT_BUDGET_EXCEEDED` with nothing reserved. -/
def hotFeeBurnRefused : Bool :=
  let cfg := federation false
  let req := feeBurn 50 (coin 30 9000)
  let tried := doSpend cfg (Federation.initial cfg) 1 feeBurnEnv req
  let refusal := Refusal.signView .hotBudget
  outputValue (policy.destinations req.hot.tx) == burnOutflow &&
    inputValue req.hot.facts - outputValue req.hot.tx.outputs == 900 &&
    burnOutflow + 900 > policy.hotMaxTx && refusal.code == .HOT_BUDGET_EXCEEDED &&
    lastBody tried == some (.reply (.refused refusal)) &&
    (stateAt tried).hotLedger.isEmpty && (stateAt tried).candidates.isEmpty

/-- Three such spends, each within the per-transaction cap. The window books destination
    plus fee for the first two, so the third is refused although their outflows sum to three
    units. -/
def hotFeeBurnWindow : Bool :=
  let cfg := federation false
  let request := fun (n : Nat) => feeBurn (52 + 2 * n).toUInt8 (coin (31 + n) 8000)
  let two := [0, 1].foldl (fun w n => doSpend cfg w 1 feeBurnEnv (request n)) (Federation.initial cfg)
  let third := doSpend cfg two 1 feeBurnEnv (request 2)
  let refusal := Refusal.signView .hotVelocity
  ledgerCharge (stateAt two).hotLedger == 2 * (burnOutflow + 800) &&
    (stateAt two).candidates.length == 4 &&
    2 * (burnOutflow + 800) ≤ policy.hotMaxWindow && 3 * (burnOutflow + 800) > policy.hotMaxWindow &&
    refusal.code == .HOT_VELOCITY_EXCEEDED &&
    lastBody third == some (.reply (.refused refusal)) &&
    (stateAt third).hotLedger == (stateAt two).hotLedger && (stateAt third).candidates.length == 4

end S25.Exhibits
