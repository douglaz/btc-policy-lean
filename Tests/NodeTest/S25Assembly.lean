import Tests.NodeTest.Core
import Tests.NodeTest.S25Ingress
import Node.S25.Operator

namespace Tests.NodeTest.S25Assembly

open Lean Node Verifier Tests.NodeTest.S25Ingress

private def channel (service : S25Ingress.Service) (step : S25.NodeState → S25.StepEnv → S25.StepResult) :
    IO S25.StepResult := do
  let .ok (some result) ← IO.wait (← service.shared.spawnOwner .channel (·.transact step))
    | throw (IO.userError "S25 assembly fixture owner failed")
  return result

/-- Remote shares from `peer` on every input, through the admitted partial transition. -/
private def remote (service : S25Ingress.Service) (c : S25.Candidate) (peer : S25.NodeId) (key : UInt8) :
    IO Unit := do
  let cfg := service.shared.config
  for (fact, index) in c.checked.inputFacts.zipIdx do
    let some signature := Secret.signShare (← scalar key) (Encoding.be 32 (cfg.crypto.signingMessage c.checked.tx fact index))
      | throw (IO.userError "S25 fixture share")
    let msg : S25.PartialMessage := ⟨cfg.policy.wallet, c.id, c.checked.txid, c.checked.userSigHash, true, index, peer,
      signature⟩
    let header : S25.ChannelHeader := { peer, authOk := true, nonce := [], sentAt := 0 }
    check ((← channel service (S25Partial.admittedStep cfg header msg)).obs.body == .reply .ok)
      s!"S25 remote share from {peer} was refused"

private def started : IO (Option Http.Write) := do
  let write ← IO.Promise.new
  write.resolve (.ok ())
  return some write

/-- Records every payload copy it is handed. Writes only through the fence. -/
structure Probe where
  copies : IO.Ref (List ByteArray)
  opened : IO.Ref (List S25.Digest)
  exports : IO.Ref (List S25.Digest)
  writes : IO.Ref Nat

private def Probe.new : IO Probe := return ⟨← IO.mkRef [], ← IO.mkRef [], ← IO.mkRef [], ← IO.mkRef 0⟩

/-- `beforeFence` runs after the handoff is claimed and before its fence. -/
private def Probe.port (probe : Probe) (accepted : Option S25Assembly.Acceptance) (answer : S25.BackendResult)
    (beforeFence : IO Unit := pure ()) (session : Option S25.OperatorSession := none) (rate : Option Nat := none) :
    S25Assembly.Port :=
  let write := fun (fence : Http.WriteFence) => do
    beforeFence
    let sent ← fence started
    if sent.isSome then probe.writes.modify (· + 1)
    return sent.isSome
  { accepts := fun _ _ => pure accepted
    requirement := pure rate
    submit := fun bytes fence => do
      probe.copies.modify (bytes :: ·)
      return if ← write fence then answer else .unknown
    openOperator := fun parent => do
      probe.opened.modify (parent :: ·)
      return session.map fun session =>
        { session
          exportParent := fun parent fence => do
            probe.copies.modify (parent.bytes :: ·)
            let sent ← write fence
            if sent then probe.exports.modify (parent.txid :: ·)
            return if sent then answer else .unknown
          close := pure () } }

private def Probe.wiped (probe : Probe) : IO Bool := return (← probe.copies.get).all zero

private def job (run : Locks.Section → IO α) : IO α := do
  IO.ofExcept (← IO.wait (← Locks.spawn run))

private def propose (service : S25Ingress.Service) (port : S25Assembly.Port) (c : S25.Candidate)
    (view : S25.ChainView) : IO (Option Nat) :=
  job fun worker => Node.S25Assembly.propose service.shared worker port c.id view

private def handoff (service : S25Ingress.Service) (port : S25Assembly.Port) (id : Nat) (view : S25.ChainView) :
    IO (Option S25.BackendResult) :=
  job fun worker => Node.S25Assembly.handoff service.shared worker port id view

private def openHot (dir : System.FilePath) (clock : IO.Ref (Nat × Nat)) (shares : List (S25.NodeId × UInt8)) :
    IO (S25Ingress.Service × S25.Candidate × S25.ChainView) := do
  -- Member 0 needs a real key here to sign remote shares.
  let service ← fixture dir (source := some (fixtureClock clock)) (memberZero := Encoding.bigValue (← publicKey 15))
  sent service dir "normal.json"
  check ((← send service dir "exact.channel" true).status == 200) "S25 Hot Carrier did not open"
  let hot ← candidate service .hot
  for (peer, key) in shares do remote service hot peer key
  clock.set (1040, 50)
  return (service, hot, { ← directView service hot with packageChecked := true })

private def exposed (state : S25.NodeState) (c : S25.Candidate) : Bool :=
  state.hotLedger.any (fun r => r.member == c.id && r.exposed)

private def resident (state : S25.NodeState) (c : S25.Candidate) (p : S25.Candidate → Bool) : Bool :=
  (S25.Candidate.find state c.id).any p

private def hot (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, view) ← openHot dir clock [(0, 15), (2, 14)]
  let probe ← Probe.new
  check ((← propose service (probe.port (some .belowFee) .refused (rate := some 1000000)) c view).isNone && (← probe.opened.get).isEmpty)
    "S25 below-fee Hot contacted the escape operator"
  let some first ← propose service (probe.port (some .accepted) .refused) c view
    | throw (IO.userError "S25 remote-only Hot proposal was refused")
  let proposed ← snapshot service
  check (!exposed proposed c && proposed.effectJournal.rows.isEmpty) "S25 remote-only proposal used the local witness"
  check ((← handoff service (probe.port (some .accepted) .refused) first view) == some .refused)
    "S25 remote-only Hot handoff did not reach the backend"
  let refused ← snapshot service
  check (exposed refused c && resident refused c (!·.wasBroadcast) &&
    refused.effectJournal.handoffs == [(first, .broadcast)] &&
    refused.effectJournal.results == [(first, .refused)])
    "S25 remote-only Hot handoff left the charge unexposed or marked a refusal broadcast"
  let unavailable := probe.port (some .accepted) .unknown
  for _ in [:2] do
    check ((← handoff service unavailable first view) == some .unknown) "S25 unknown Hot answer blocked a retry"
  let unknown ← snapshot service
  check (unknown.effectJournal.handoffs == [(first, .broadcast)] &&
    unknown.effectJournal.results == [(first, .unknown)]) "S25 retries grew records for one handoff"
  let some second ← propose service (probe.port (some .accepted) .broadcast) c view
    | throw (IO.userError "S25 refused Hot was not retryable")
  check ((← snapshot service).effectJournal.proposals.map (·.id) == [second])
    "S25 completed unknown answer retained a proposal"
  check ((← handoff service (probe.port (some .accepted) .broadcast) second view) == some .broadcast)
    "S25 Hot retry did not broadcast"
  let sent ← snapshot service
  check (resident sent c (·.wasBroadcast) && sent.ledger == refused.ledger) "S25 broadcast did not mark the exact Hot"
  check ((← propose service (probe.port (some .accepted) .broadcast) c view).isNone) "S25 broadcast Hot was proposed again"
  check (← probe.wiped) "S25 Hot handoff kept its payload copy"

  -- A withheld local witness enters only through its journaled local-witness authorization.
  clock.set (1000, 10)
  let (service, c, view) ← openHot dir clock [(2, 14)]
  check ((← propose service (probe.port none .broadcast) c view).isNone) "S25 proposal used unknown acceptance"
  let unknown ← snapshot service
  check (unknown.effectJournal.rows.length == 1 && unknown.effectJournal.queue.isEmpty &&
    unknown.effectJournal.proposals.isEmpty && exposed unknown c) "S25 local witness lacked its exact journal row"
  check ((← propose service (probe.port (some .accepted) .broadcast) c view).isSome &&
    (← snapshot service).effectJournal.rows == unknown.effectJournal.rows) "S25 local witness proposal was refused"

/-- Arm or poison lands after the handoff is claimed, before its fence. -/
private def stale (dir : System.FilePath) : IO Unit := do
  for poison in [false, true] do
    let clock ← IO.mkRef (1000, 10)
    let (service, c, view) ← openHot dir clock [(0, 15), (2, 14)]
    let probe ← Probe.new
    let some id ← propose service (probe.port (some .accepted) .broadcast) c view
      | throw (IO.userError "S25 race proposal was refused")
    let before ← snapshot service
    let race : IO Unit := if poison then service.shared.poisonLatch else do
      sent service dir "duress.json"
      check ((← send service dir "alternate.channel" true).status == 200) "S25 duress Carrier did not arm"
    check ((← handoff service (probe.port (some .accepted) .broadcast race) id view).isNone && (← probe.writes.get) == 0)
      s!"S25 handoff raced by {if poison then "poison" else "arm"} reached the socket"
    let after ← snapshot service
    check ((after.armed || after.poisoned) && !exposed after c && after.ledger == before.ledger &&
      after.effectJournal.handoffs.isEmpty && after.effectJournal.results.isEmpty &&
      resident after c (!·.wasBroadcast)) "S25 cancelled Hot proposal changed exposure, journal or broadcast state"
    check (← probe.wiped) "S25 cancelled Hot proposal kept its payload copy"

private def escapeView (service : S25Ingress.Service) (c : S25.Candidate) : IO S25.ChainView := do
  let view ← directView service c
  return { view with packageChecked := true
                     preWitness := some ⟨c.gen, c.checked, view.stamp⟩ }

/-- A Duress pair with a quorum on its Escape, ticked at `T`. -/
private def dueEscape (dir : System.FilePath) (clock : IO.Ref (Nat × Nat))
    (persist : BaseIO Bool := pure true) (beforeTick : IO Unit := pure ()) :
    IO (S25Ingress.Service × S25.Candidate × Nat) := do
  let service ← fixture dir (source := some (fixtureClock clock)) (persist := persist)
  sent service dir "duress.json"
  check ((← send service dir "alternate.channel" true).status == 200) "S25 Escape Carrier did not open"
  let c ← candidate service .escape
  remote service c 2 14
  let deadline := (← snapshot service).overlayDeadline
  clock.set (deadline, 70)
  job fun worker => do
    beforeTick
    service.shared.deadlineTick worker
  return (service, c, deadline)

private def escapeLatchFailure (dir : System.FilePath) (mode : String) : IO Unit := do
  let loaded ← IO.mkRef (none : Option Lifecycle.Loaded)
  let result ← IO.mkRef (none : Option Bool)
  let clock ← IO.mkRef (1000, 10)
  let (service, c, _) ← dueEscape dir clock
    (do
      let some lifecycle ← loaded.get | return false
      let persisted ← lifecycle.persistLatch
      result.set (some persisted)
      return persisted)
    (do
      let .ok (file, _, _) ← Secret.openConfigFile (dir / mode).toString true
        | throw (IO.userError "S25 latch fault fixture could not open its configuration")
      let .ok lifecycle ← Lifecycle.load file | throw (IO.userError "S25 latch fault fixture could not load")
      let .ok () ← lifecycle.claim | throw (IO.userError "S25 latch fault fixture could not claim")
      loaded.set (some lifecycle))
  let latch ← service.shared.latches
  check ((← result.get) == some false && latch.locked && !latch.poisoned)
    "S25 failed latch persistence did not leave ordinary Lockdown"
  for name in ["normal.json", "refresh.json"] do
    let reply ← send service dir name
    check (reply.status == 200 && field (← json reply) ["refusal", "code"] == some (.str "FRAUD_SUSPECTED"))
      "S25 failed latch persistence did not refuse new signing"
  let probe ← Probe.new
  let port := probe.port (some .accepted) .broadcast
  let view ← escapeView service c
  let some id ← propose service port c view | throw (IO.userError "S25 failed latch persistence blocked Escape combine")
  check ((← handoff service port id view) == some .broadcast) "S25 failed latch persistence blocked Escape release"

private def escape (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, deadline) ← dueEscape dir clock
  let probe ← Probe.new
  let standalone ← escapeView service c
  let some first ← propose service (probe.port (some .accepted) .broadcast) c standalone
    | throw (IO.userError "S25 standalone Escape proposal was refused")
  check ((← handoff service (probe.port (some .accepted) .broadcast) first standalone) == some .broadcast)
    "S25 standalone Escape did not broadcast"
  let sent ← snapshot service
  check (sent.lockedDown && sent.effectJournal.handoffs == [(first, .broadcast)] && resident sent c (!·.wasBroadcast))
    "S25 standalone Escape handoff was not recorded apart from its answer"

  -- Below the standalone floor, only a past-horizon export to an authenticated session.
  let session : S25.OperatorSession := ⟨service.shared.config.policy.wallet, 70, c.checked.txid, .loopback, true, true⟩
  let cpfp := standalone
  let opening := fun session => probe.port (some .belowFee) .broadcast (session := session) (rate := some 50000)
  let exporter := opening (some session)
  clock.set (deadline + 6, 76)
  check ((← propose service (probe.port (some .refused) .broadcast (session := some session) (rate := some 50000)) c cpfp).isNone)
    "S25 Escape rejected for another reason became a CPFP export"
  clock.set (deadline + 5, 75)
  check ((← propose service exporter c cpfp).isNone) "S25 Escape exported at the local horizon"
  check ((← probe.opened.get).isEmpty) "S25 escape operator was contacted without a due fee shortfall"
  -- The window closes while the backend answers the fee question.
  let closing := { exporter with requirement := do
    clock.set (deadline + 11, 81)
    return some 50000 }
  clock.set (deadline + 6, 76)
  check ((← propose service closing c cpfp).isNone && (← probe.opened.get).isEmpty)
    "S25 escape operator was contacted after the window closed"
  clock.set (deadline + 6, 76)
  let some id ← propose service exporter c cpfp | throw (IO.userError "S25 CPFP Escape proposal was refused")
  let refusals : List (String × Option S25.OperatorSession × S25.ChainView) := [
    ("an unauthenticated session", some { session with authenticated := false }, cpfp),
    ("an unauthorized session", some { session with authorized := false }, cpfp),
    ("another vault's session", some { session with wallet := session.wallet + 1 }, cpfp),
    ("another parent's session", some { session with parent := session.parent + 1 }, cpfp),
    ("another recipient's session", some { session with recipient := 71 }, cpfp),
    ("a session on another link", some { session with link := .mutualTls 170 71 }, cpfp),
    ("no session", none, cpfp),
    ("missing pre-witness evidence", some session, { cpfp with preWitness := none }),
    ("stale evidence", some session, { cpfp with stamp := cpfp.stamp + 1 }),
    ("an unfresh view", some session, { cpfp with fresh := false })]
  for (label, session, view) in refusals do
    check ((← handoff service (opening session) id view).isNone) s!"S25 Escape exported with {label}"
  check ((← probe.exports.get).isEmpty) "S25 refused export reached the session"
  check ((← handoff service exporter id cpfp) == some .broadcast &&
    (← probe.exports.get) == [c.checked.txid]) "S25 CPFP parent was not exported"
  let exported ← snapshot service
  check (exported.effectJournal.handoffs == [(id, .exportParent 70)] &&
    exported.effectJournal.proposals.map (·.id) == [id]) "S25 export was not recorded under its effect id"

  -- DUR-31: settlement and eviction never suppress an eligible in-window Escape retry.
  let observed : S25.VerifiedTx := ⟨c.checked.tx, standalone.stamp, true, false⟩
  for _ in [:3] do
    let _ ← job fun worker => service.shared.observeSettlement worker standalone observed
  let settled ← snapshot service
  check (settled.effectJournal.settlements == [id]) "S25 repeated settlements grew the presence record"
  check (resident settled c (fun e => !e.terminal && !e.wasBroadcast) &&
    settled.retainedHistory == exported.retainedHistory && settled.ledger == exported.ledger)
    "S25 settlement suppressed the selected Escape or changed history"
  check ((← propose service (probe.port (some .accepted) .broadcast) c standalone).isSome) "S25 Escape retry was suppressed"
  check (← probe.wiped) "S25 Escape handoff kept its payload copy"

  -- The production walk is complete, and a walk stopped by a bound excludes nothing.
  let l := sent.lineage .normative c.checked
  let stopped := sent.lineage ⟨256, 0, 0⟩ c.checked
  check (l.complete && l.edges == c.checked.inputs.length && !stopped.complete && stopped.consumed standalone == [])
    "S25 Escape lineage bound differs from the normative walk"
  -- A stopped target walk keeps every record without walking the others.
  let many := List.replicate 4000 c.checked
  let full : S25.NodeState := { sent with retainedHistory.accepted := many }
  let timed := fun (target : S25.Lineage) => do
    let start ← IO.monoNanosNow
    let kept ← IO.lazyPure fun _ => (full.countable .normative c.checked target many).length
    return (kept, (← IO.monoNanosNow) - start)
  let (walked, slow) ← timed l
  let (kept, quick) ← timed { l with complete := false }
  check (walked == many.length && kept == many.length && 4 * quick < slow)
    "S25 stopped target walk still walked the other records"

private def settlement (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, view) ← openHot dir clock [(0, 15), (2, 14)]
  let before ← snapshot service
  let missing : S25.VerifiedTx := ⟨c.checked.tx, view.stamp, false, false⟩
  check ((← job fun worker => service.shared.observeSettlement worker view missing).body != .reply .ok &&
    (← snapshot service).pendingLog == before.pendingLog) "S25 unverified presence settled a Hold"
  let present : S25.VerifiedTx := ⟨c.checked.tx, view.stamp, true, false⟩
  let _ ← job fun worker => service.shared.observeSettlement worker view present
  let settled ← snapshot service
  check (before.pendingLog.length == 1 && settled.pendingLog.isEmpty && resident settled c (·.terminal) &&
    resident settled c (!·.wasBroadcast) && settled.ledger == before.ledger &&
    settled.retainedHistory == before.retainedHistory) "S25 settlement did not clear the Hold or kept the Hot live"
  -- Eviction, a reorganization or a later unrelated settlement leaves it terminal.
  let _ ← job fun worker => service.shared.observeSettlement worker { view with stamp := view.stamp + 1 } missing
  let unrelated : S25.VerifiedTx := ⟨{ c.checked.tx with inputs := [⟨⟨99, 0⟩, 0⟩] }, view.stamp, true, false⟩
  let _ ← job fun worker => service.shared.observeSettlement worker view unrelated
  let probe ← Probe.new
  check ((← propose service (probe.port (some .accepted) .broadcast) c view).isNone &&
    (← snapshot service).pendingLog.isEmpty && resident (← snapshot service) c (·.terminal))
    "S25 terminal Hot or its Hold revived after eviction"

def runtime (service : S25Ingress.Service) (client : Rpc.Client) : IO S25Runtime.Runtime := do
  return {
    shared := service.shared, service, reads := ← S25Http.create service.shared, client
    port := S25Assembly.core client client (fun _ => pure none)
    identity := service.identity, channelKey := ← scalar 12,
    limits := ⟨1, [], "", 4096, 1024, 64 * 1024 * 1024, 600, 64, 65536, 5⟩,
    witness := [0x51], partialWaits := ← IO.mkRef []
    vault := ← VaultCache.create client (.create .empty 0 ⟨#[0x51]⟩) }

/-- Bitcoin Core over JSON-RPC batches. `answer` maps a method and its params to a result or Core's
    error code; an unknown call fails the request. Every call is logged in order. -/
private def coreFixture (answer : String → Json → IO (Option (Except Int String))) (log : IO.Ref (List String)) :
    Rpc.Client := Id.run do
  let post := fun (body : ByteArray) => (do
    let .ok (.arr calls) := Json.parse (String.fromUTF8! body) | throw .malformed
    let rows ← calls.mapM fun call => do
      let some (.str method) := field call ["method"] | throw Http.Failure.malformed
      let some args := field call ["params"] | throw Http.Failure.malformed
      let some id := field call ["id"] | throw Http.Failure.malformed
      log.modify (· ++ [s!"{method} {args.compress}"])
      let some reply ← answer method args | throw Http.Failure.malformed
      return "{\"jsonrpc\":\"2.0\",\"id\":" ++ id.compress ++ (match reply with
        | .ok result => ",\"result\":" ++ result
        | .error code => ",\"error\":{\"code\":" ++ toString code ++ "}") ++ "}"
    return ("[" ++ String.intercalate "," rows.toList ++ "]").toUTF8 : Http.Call ByteArray)
  return { now := pure 0, post := fun _ body _ _ _ => post body, long := fun _ body _ _ => post body }

private structure Held where
  point : S25.Outpoint
  amount : Nat
  depth : Nat := 1
  script : String := "51"

/-- What the scripted backend holds. -/
private structure Facts where
  tip : Backend.Anchor := ⟨1, 17⟩
  coins : List Held
  /-- On the chain, and spent in the mempool. -/
  mined : List Held := []
  resident : List S25.Digest := []
  confirmed : List S25.Digest := []
  /-- The transactions that spend the points asked for, in the order asked. -/
  spenders : List S25.Digest := []
  rate : String := "0.00001000"
  /-- The mempool's verdict on `sent`. -/
  verdict : String := "\"allowed\":true"
  sent : S25.Digest := 0

/-- A backend over `Facts`. `before` runs ahead of each answer. Another transaction arrives before
    every read of the whole mempool. -/
private structure Backed where
  facts : IO.Ref Facts
  before : IO.Ref (String → IO Unit)
  log : IO.Ref (List String)
  arrivals : IO.Ref Nat

private def Backed.create (facts : Facts) : IO Backed :=
  return ⟨← IO.mkRef facts, ← IO.mkRef fun _ => pure (), ← IO.mkRef [], ← IO.mkRef 0⟩

/-- Runs `act` as the second collection of each view starts, when its first key is asked for again. -/
private def Backed.between (b : Backed) (act : IO Unit) (method : String) : IO Unit := do
  let asked := ((← b.log.get).reverse.takeWhile (!·.startsWith "getblockchaininfo")).reverse
  if method == "gettxout" && asked.length > 1 && asked.head? == asked.getLast? then act

private def Backed.count (b : Backed) (call : String) : IO Nat := return ((← b.log.get).filter (·.startsWith call)).length

private def Backed.client (b : Backed) : Rpc.Client := coreFixture (log := b.log) fun method args => do
  (← b.before.get) method
  let facts ← b.facts.get
  let arrivals ← b.arrivals.modifyGet fun n => (n, n + 1)
  let arg := fun (index : Nat) => (args.getArrVal? index).toOption.getD .null
  let id := ((arg 0).getStr?.toOption.bind fun s => (BackendJson.hash (.string s)).toOption).getD 0
  let hash := fun id => (toJson (BackendJson.display id)).compress
  let row := fun (coin : Held) => s!"\{\"txid\":{hash coin.point.txid},\"vout\":{coin.point.index}," ++
    s!"\"amount\":{Core.coinText coin.amount},\"scriptPubKey\":\"{coin.script}\",\"height\":1}"
  return match method with
  | "getblockchaininfo" => some (.ok s!"\{\"blocks\":{facts.tip.height},\"bestblockhash\":{hash facts.tip.hash}}")
  | "getblockhash" => some (.ok (hash facts.tip.hash))
  | "getblockheader" => some (.ok (s!"\{\"hash\":{hash facts.tip.hash},\"height\":{facts.tip.height}," ++
      "\"confirmations\":1,\"mediantime\":100}"))
  | "gettxspendingprevout" => some <| .ok <| (Json.arr <| (((arg 0).getArr?.toOption.getD #[]).zip facts.spenders.toArray).map
      fun (point, id) => point.setObjVal! "spendingtxid" (toJson (BackendJson.display id))).compress
  | "getmempoolinfo" => some (.ok s!"\{\"mempoolminfee\":{facts.rate},\"minrelaytxfee\":0.00001000}")
  | "getrawmempool" => some (.ok s!"\{\"txids\":[],\"mempool_sequence\":{arrivals}}")
  | "scantxoutset" => some (.ok (s!"\{\"success\":true,\"height\":1,\"bestblock\":{hash facts.tip.hash}," ++
      s!"\"unspents\":[{",".intercalate ((facts.coins.filter (0 < ·.depth) ++ facts.mined).map row)}]}"))
  | "gettxout" =>
    let seen := if arg 2 == .bool true then facts.coins else facts.coins.filter (0 < ·.depth) ++ facts.mined
    some <| .ok <| match seen.find? (fun coin => coin.point.txid == id && toJson coin.point.index == arg 1) with
      | some coin => s!"\{\"value\":{Core.coinText coin.amount},\"confirmations\":{coin.depth}," ++
          s!"\"scriptPubKey\":\{\"hex\":\"{coin.script}\"}}"
      | none => "null"
  | "getmempoolentry" => some (if facts.resident.contains id then .ok "{}" else .error (-5))
  | "getrawtransaction" => some <| if facts.confirmed.contains id then .ok s!"\{\"txid\":{hash id},\"confirmations\":1}"
      else .error (-5)
  | "testmempoolaccept" => some (.ok s!"[\{\"txid\":{hash facts.sent},{facts.verdict}}]")
  | "sendrawtransaction" => some (.ok (hash facts.sent))
  | _ => none

private def Backed.boot (b : Backed) (service : S25Ingress.Service) : IO S25Runtime.Runtime := do
  let rt ← runtime service b.client
  rt.vault.refresh
  for job in ← rt.vault.running do IO.wait job
  rt.vault.refresh
  b.log.set []
  return rt

/-- A checked transaction of the vault with the user's signatures. -/
private def member (cfg : S25.Config) (role : S25.Role) (inputs : List S25.InputFact) (outputs : List S25.Output) :
    IO S25.CheckedTx := do
  let tx : S25.UnsignedTx := { inputs := inputs.map fun fact => ⟨fact.point, 0xfffffffd⟩, outputs }
  let userSigs ← inputs.zipIdx.mapM fun (fact, index) => do
    let some signature := Secret.signShare (← scalar 1) (Encoding.be 32 (cfg.crypto.signingMessage tx fact index))
      | throw (IO.userError "S25 fixture user signature")
    return signature
  match S25.checkedMember cfg 1200 role
      { bytes := .empty, tx, facts := inputs, userSigs, sizeLower := 100, sizeUpper := 200, retainedBytes := 500 } (inputs.map (⟨·, some 100⟩)) [] with
  | .ok checked => return checked
  | .error refusal => throw (IO.userError s!"S25 fixture member was refused: {repr refusal}")

private def accept (service : S25Ingress.Service) (tx : S25.CheckedTx) : IO Unit :=
  discard <| channel service fun state env =>
    let history := { state.retainedHistory with accepted := state.retainedHistory.accepted ++ [tx] }
    S25.Node.step service.shared.config { state with retainedHistory := history } env .pending

/-- WTC-10: the Escape denominator is the vault's unspent outputs at one tip. A confirmed coin spent in
    the mempool is gone; an output of an authorized mempool transaction is counted. -/
private def watchedCoverage (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, _, _) ← openHot dir clock []
  let escape ← candidate service .escape
  let cfg := service.shared.config
  let some target := escape.checked.inputFacts.head? | throw (IO.userError "S25 target fixture input")
  -- A confirmed vault coin that an authorized Refresh in the mempool spends into vault change.
  let spent : S25.InputFact := { target with point := ⟨target.point.txid + 1, 0⟩, amount := 5500 }
  let parent ← member cfg .refresh [spent] [⟨[0x51], 5000⟩]
  for authorized in [false, true] do
    if authorized then accept service parent
    let b ← Backed.create { coins := [⟨target.point, 10000, 1, "51"⟩, ⟨⟨parent.txid, 0⟩, 5000, 0, "51"⟩], mined := [⟨spent.point, 5500, 1, "51"⟩] }
    let state ← snapshot service
    -- WTC-5: without a cache at the tip the read refuses and scans nothing.
    check (!(← (← runtime service b.client).view state escape).chain.fresh && (← b.count "scantxoutset") == 0)
      "S25 Escape read served without a cache or scanned"
    let rt ← b.boot service
    let view := (← rt.view state escape).chain
    check ((← b.count "scantxoutset") == 0) "S25 Escape read scanned"
    let expected := if authorized then 15000 else 10000
    check (view.fresh && state.protectedValue escape.checked view == some expected &&
      state.escapeCoverageOk cfg escape.checked view == !authorized)
      s!"S25 Escape coverage {if authorized then "omitted an authorized mempool vault output"
        else "counted a vault coin spent in the mempool"}"
    b.facts.modify ({ · with tip := ⟨2, 18⟩ })
    check (!(← rt.view state escape).chain.fresh) "S25 Escape read served a cache behind the tip"

/-- CNF-92, CNF-109: an Escape over two unconfirmed parents that share theirs. Each collection names
    every key once. An ancestor that stands neither in the mempool nor on the chain, or one ancestor
    too many, proves nothing. -/
private def ancestry (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  sent service dir "duress.json"
  check ((← send service dir "alternate.channel" true).status == 200) "S25 Escape Carrier did not open"
  let c ← candidate service .escape
  let cfg := service.shared.config
  let some fact := c.checked.inputFacts.head? | throw (IO.userError "S25 target fixture input")
  let coin := fun id index amount => ({ fact with point := ⟨id, index⟩, amount } : S25.InputFact)
  let vault := fun amount => (⟨[0x51], amount⟩ : S25.Output)
  let exit := fun amount => (⟨[0x53], amount⟩ : S25.Output)
  let (one, two) := (coin 70 0 20000, coin 71 0 20000)
  let top ← member cfg .refresh [one, two] [vault 19500, vault 19500]
  let left ← member cfg .refresh [coin top.txid 0 19500] [vault 19000]
  let right ← member cfg .refresh [coin top.txid 1 19500] [vault 19000]
  let target ← member cfg .escape [coin left.txid 0 19000, coin right.txid 0 19000] [exit 36000]
  for tx in [top, left, right] do accept service tx
  let escape := { c with checked := target }
  let state ← snapshot service
  let held := fun (facts : List S25.InputFact) depth => facts.map fun fact => (⟨fact.point, fact.amount, depth, "51"⟩ : Held)
  let base : Facts := { coins := held target.inputFacts 0, mined := held [one, two] 1, resident := [top.txid, left.txid, right.txid] }
  let b ← Backed.create base
  let rt ← b.boot service
  let pinned ← rt.view state escape
  check (pinned.chain.fresh && pinned.chain.preWitness.isSome && pinned.chain.watched == target.inputFacts &&
    [top, left, right].all (pinned.chain.activeAuthorized.contains ·.txid)) "S25 Escape over authorized unconfirmed parents was refused"
  let log ← b.log.get
  check ((← b.count "getrawmempool") == 0) "S25 Escape read asked for the whole mempool"
  let named := log.filter fun line => ["gettxout", "getmempoolentry", "getrawtransaction"].any (line.startsWith ·)
  check ((named.all fun line => named.count line == 2) &&
    (← b.count "getmempoolentry") == 4 && (← b.count "getrawtransaction") == 2) "S25 Escape read did not name each key once per collection"
  let mined := { base with resident := [left.txid, right.txid], confirmed := [top.txid], mined := held (left.inputFacts ++ right.inputFacts) 1 }
  let absent := { base with resident := [left.txid, right.txid] }
  b.facts.set absent
  check (!(← rt.view state escape).chain.fresh) "S25 Escape was released over an ancestor that is gone"
  b.facts.set mined
  let later ← rt.view state escape
  check (later.chain.fresh && !later.agrees pinned) "S25 Escape evidence outlived a change of an ancestor's status"
  -- A second look across which an ancestor's status changes is refused both times.
  for changed in [absent, mined] do
    b.facts.set base
    b.log.set []
    let turns ← IO.mkRef 0
    b.before.set <| b.between do
      turns.modify (· + 1)
      b.facts.set (if (← turns.get) % 2 == 1 then changed else base)
    check (!(← rt.view state escape).chain.fresh && (← turns.get) == 2)
      "S25 Escape was released over an ancestor whose status changed"
  b.before.set fun _ => pure ()
  -- 24 unconfirmed ancestors are proved, 25 are not.
  let mut parents := []
  let mut next := one
  for count in [1:26] do
    let tx ← member cfg .refresh [next] [vault (next.amount - 500)]
    accept service tx
    parents := tx :: parents
    next := coin tx.txid 0 (next.amount - 500)
    if 24 ≤ count then
      let target ← member cfg .escape [next] [exit (next.amount - 700)]
      b.facts.set { base with coins := held [next] 0, resident := parents.map (·.txid) }
      check ((← rt.view (← snapshot service) { c with checked := target }).chain.fresh == (count == 24))
        s!"S25 Escape took the wrong number of unconfirmed ancestors: {count}"

/-- CNF-109: a Refresh that replaces another. The mempool hides both coins, so only the chain's own view
    can ground them, and one transaction must spend them all. -/
private def replacement (_ : System.FilePath) : IO Unit := do
  let points : List S25.Outpoint := [⟨70, 0⟩, ⟨71, 0⟩]
  let held := points.map fun point => ({ point, amount := 5000 } : Held)
  let read := fun facts => do
    let b ← Backed.create facts
    return (← S25Backend.preflight b.client [0x51] true [points], ← b.log.get)
  let base : Facts := { coins := [], mined := held, spenders := [90, 90] }
  let (view, log) ← read base
  check (view.fresh && view.prevouts.map (·.fact.point) == points.reverse && view.allowedReplacement == some 90 &&
    view.unconfirmedClaims.length == 2) "S25 Refresh replacement was not grounded on the chain"
  let named := log.filter fun line => line.startsWith "gettx"
  check (named.length == 10 && named.all fun line => named.count line == 2) "S25 Refresh read did not name each key once per collection"
  let (view, _) ← read { base with mined := held.take 1 }
  check (view.prevouts.length == 1) "S25 Refresh replaced over a parent that neither the chain nor the mempool holds"
  let (view, _) ← read { base with spenders := [90, 91] }
  check view.allowedReplacement.isNone "S25 Refresh replaced two transactions"

/-- CNF-92: the production release pass. The named observations change across the two collections, then
    after them and before each authority step. -/
private def release (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, deadline) ← dueEscape dir clock
  let cfg := service.shared.config
  let some target := c.checked.inputFacts.head? | throw (IO.userError "S25 target fixture input")
  let coin := fun id amount => ({ target with point := ⟨id, 0⟩, amount } : S25.InputFact)
  let parent ← member cfg .refresh [coin 71 500] [⟨[0x51], 480⟩]
  accept service parent
  let small : Held := ⟨⟨70, 0⟩, 40, 1, "51"⟩
  let change : Held := ⟨⟨parent.txid, 0⟩, 480, 0, "51"⟩
  let own : Held := ⟨target.point, target.amount, 1, "51"⟩
  let base : Facts := { coins := [own, small, change], sent := c.checked.txid }
  let b ← Backed.create base
  let rt ← b.boot service
  let pass := fun (before : String → IO Unit) => do
    b.facts.set base
    b.log.set []
    b.before.set before
    job rt.releasePass
    return (← b.count "testmempoolaccept", ← b.count "sendrawtransaction")
  check ((← pass fun _ => pure ()) == (2, 1)) "S25 release pass did not hand off a due Escape"
  check ((← b.count "getrawmempool") == 0) "S25 release pass asked for the whole mempool"
  -- DUR-37: a backend that leaves this call open for its whole deadline then costs the delivery nothing.
  check ((← b.count "getmempoolinfo") == 0) "S25 release pass asked for a fee requirement that nothing needs"
  let at_ := fun (nth : Nat) (action : IO Unit) (method : String) => do
    if method == "testmempoolaccept" && (← b.count method) == nth then action
  let with_ := fun coins => fun (facts : Facts) => { facts with coins }
  for (name, changed) in ([
      ("the tip", fun facts => { facts with tip := ⟨2, 18⟩ }),
      ("a cached coin", with_ [own, change]), ("a cached coin's value", with_ [own, { small with amount := 41 }, change]),
      ("a cached coin's script", with_ [own, { small with script := "52" }, change]),
      ("a cached coin's confirmation", with_ [own, { small with depth := 0 }, change]),
      ("an authorized output", with_ [own, small]), ("an authorized output's value", with_ [own, small, { change with amount := 479 }]),
      ("an authorized output's script", with_ [own, small, { change with script := "52" }]),
      ("an authorized output's confirmation", with_ [own, small, { change with depth := 1 }]),
      ("the target's input", with_ [small, change]),
      ("the target", fun facts => { facts with resident := [c.checked.txid] })] : List (String × (Facts → Facts))) do
    let turns ← IO.mkRef 0
    let toggled ← pass <| b.between do
      turns.modify (· + 1)
      b.facts.set (if (← turns.get) % 2 == 1 then changed base else base)
    check (toggled == (0, 0)) s!"S25 Escape was released while {name} changed between two collections"
    for step in [1, 2] do
      check ((← pass (at_ step (b.facts.modify changed))) == (step, 0))
        (if step == 1 then s!"S25 Escape was proposed after {name} changed" else s!"S25 Escape left after {name} changed")
  for step in [1, 2] do
    let later ← member cfg .refresh [coin (80 + step) 500] [⟨[0x51], 480⟩]
    check ((← pass (at_ step (accept service later))) == (step, 0)) "S25 Escape used a view older than an authorization"
  -- WTC-15: the fee requirement may move while the fresh test still passes.
  check ((← pass (at_ 2 (b.facts.modify ({ · with rate := "0.00002000" })))) == (2, 1)) "S25 Escape was refused for a fee requirement it meets"
  -- An export needs the shortfall at the last look: the listener is open, and the requirement falls.
  let probe ← Probe.new
  let session : S25.OperatorSession := ⟨cfg.policy.wallet, 70, c.checked.txid, .loopback, true, true⟩
  let rt := { rt with port := { rt.port with openOperator := (probe.port none .broadcast (session := some session)).openOperator } }
  clock.set (deadline + 6, 76)
  for falls in [false, true] do
    b.facts.set { base with rate := "0.00050000", verdict := "\"allowed\":false,\"reject-reason\":\"min relay fee not met\"" }
    b.log.set []
    probe.exports.set []
    b.before.set (at_ 5 (if falls then b.facts.modify ({ · with rate := "0.00001000" }) else pure ()))
    job rt.releasePass
    check ((← probe.exports.get).length == (if falls then 0 else 1) && (← b.count "sendrawtransaction") == 0)
      (if falls then "S25 Escape was exported after the fee requirement fell" else "S25 below-floor Escape was not exported")

/-- CNF-159: the release pass queues its partials at the sealed floor whatever the fee requirement is, also
    with no reading of it. Then Core's verdict chooses: acceptance broadcasts, and a refusal for the fee
    exports where the fee is below the requirement in sat/kvB at the exact size. -/
private def delivery (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let refused := fun reason => s!"\"allowed\":false,\"reject-reason\":\"{reason}\""
  let short := refused "min relay fee not met"
  let due := fun rate verdict => do
    clock.set (1000, 10)
    let (service, c, deadline) ← dueEscape dir clock
    clock.set (deadline + 6, 76)
    let some target := c.checked.inputFacts.head? | throw (IO.userError "S25 target fixture input")
    let b ← Backed.create { coins := [⟨target.point, target.amount, 1, "51"⟩], sent := c.checked.txid, rate, verdict }
    let probe ← Probe.new
    let session : S25.OperatorSession := ⟨service.shared.config.policy.wallet, 70, c.checked.txid, .loopback, true, true⟩
    let rt ← b.boot service
    let rt := { rt with port := { rt.port with openOperator := (probe.port none .broadcast (session := some session)).openOperator } }
    job rt.releasePass
    return (service, c, b, probe, rt)
  -- 5 sat/vB asks for more than the fee at the upper size bound and for less at the lower one.
  for rate in ["0.00005000", "0.00004000", "null", "0.00050000"] do
    let (service, c, _, probe, _) ← due rate (refused "a fixture reason")
    let rows := (← snapshot service).effectJournal.rows
    check (4 * c.checked.sizeUpper ≤ c.checked.fee && 5 * c.checked.sizeLower ≤ c.checked.fee &&
      c.checked.fee < 5 * c.checked.sizeUpper) s!"S25 fee fixture: {c.checked.fee} sat, {c.checked.sizeLower} to {c.checked.sizeUpper} vB"
    check (rows.any (·.member.commitId == c.id)) s!"S25 Escape partial waited for a fee requirement of {rate}"
    check ((← probe.opened.get).isEmpty) "S25 Escape refused for another reason opened an operator session"
  let (service, c, b, probe, rt) ← due "null" short
  let state ← snapshot service
  let some exact := (S25.Candidate.find state c.id).bind (state.finalize service.shared.config)
    | throw (IO.userError "S25 fee fixture quorum")
  let size := S25Assembly.virtualSize exact (S25Assembly.witnessed exact)
  let met := 1000 * c.checked.fee / size
  let btc := fun rate => Core.coinText rate
  for (name, rate, verdict, sent, exported) in ([
      ("accepted with no reading", "null", "\"allowed\":true", 1, 0),
      ("accepted below the requirement", btc (met + 1), "\"allowed\":true", 1, 0),
      ("refused for its fee at the requirement", btc met, short, 0, 0),
      ("refused for its fee below the requirement", btc (met + 1), short, 0, 1),
      ("refused for its fee with no reading", "null", short, 0, 0),
      ("refused for another reason", btc (met + 1), refused "a fixture reason", 0, 0)] : List (String × String × String × Nat × Nat)) do
    b.facts.modify ({ · with rate, verdict })
    b.log.set []
    probe.exports.set []
    job rt.releasePass
    check ((← b.count "sendrawtransaction") == sent && (← probe.exports.get).length == exported)
      s!"S25 Escape was delivered wrongly: {name}"

/-- SPN-39: an export asks for the fee requirement, and the backend may leave that open. A second Escape,
    which Core accepts, leaves before the first one asks. The settlement's reads come after the export. -/
private def exportsLast (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let service ← fixture dir (source := some (fixtureClock clock))
  for name in ["duress.json", "second.json"] do sent service dir name
  for name in ["alternate.channel", "second.channel"] do
    check ((← send service dir name true).status == 200) "S25 Escape Carrier did not open"
  let due := (← snapshot service).candidates.filter (·.role == .escape)
  let [short, ready] := due | throw (IO.userError s!"S25 expected two Escapes, not {due.length}")
  for c in due do remote service c 2 14
  clock.set ((← snapshot service).overlayDeadline, 70)
  job service.shared.deadlineTick
  clock.set ((← snapshot service).overlayDeadline + 6, 76)
  let some target := short.checked.inputFacts.head? | throw (IO.userError "S25 target fixture input")
  let b ← Backed.create { coins := [⟨target.point, target.amount, 1, "51"⟩] }
  let events ← IO.mkRef []
  b.before.set fun method => do if method == "gettxspendingprevout" then events.modify (· ++ ["settling"])
  let port := (← Probe.new).port none .broadcast
  let rt := { ← b.boot service with port := { port with
    accepts := fun _ bytes => return some <| match Backend.parseRaw bytes (keepStacks := false) with
      | .ok raw => if raw.id == ready.checked.txid then .accepted else .belowFee
      | .error _ => .refused
    requirement := do
      events.modify (· ++ ["asked"])
      return none
    submit := fun bytes fence => port.submit bytes fun write => fence do
      events.modify (· ++ ["sent"])
      write } }
  job rt.releasePass
  check ((← events.get) == ["sent", "asked", "settling"]) s!"S25 release pass took an export out of turn: {← events.get}"

/-- SPN-33: a checked mempool spender of a Hold's inputs settles it, with or
    without a local proposal. -/
private def releaseSettlement (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, _) ← openHot dir clock []
  clock.set (1000, 10)
  let tx := { c.checked.tx with locktime := 1 }
  let txid := BackendJson.display (CoreTransaction.txid tx)
  let log ← IO.mkRef []
  let client := coreFixture (log := log) fun method args => return Except.ok <$> match method with
    | "getblockchaininfo" => some s!"\{\"blocks\":1,\"bestblockhash\":\"{BackendJson.display 17}\"}"
    | "gettxspendingprevout" => do
      let .arr #[.arr points] := args | none
      return (Json.arr (points.map fun point => Json.mkObj
        [("txid", (field point ["txid"]).getD .null), ("vout", (field point ["vout"]).getD .null),
         ("spendingtxid", toJson txid)])).compress
    | "getrawtransaction" => some (Json.mkObj
        [("hex", toJson (hexEncode (CoreTransaction.unsignedBytes tx))), ("txid", toJson txid)]).compress
    | _ => none
  let rt ← runtime service client
  let before ← snapshot service
  job rt.releasePass
  let after ← snapshot service
  check (before.pendingLog.length == 1 && before.effectJournal.proposals.isEmpty &&
    after.pendingLog.isEmpty && resident after c (·.terminal) && after.retainedHistory == before.retainedHistory)
    "S25 release pass missed a checked mempool conflict without a proposal"

/-- The fixture's vault script is the scripted chain's other script, so this spends a vault coin. -/
private def theft (tag : Nat) : Core.Tx :=
  { inputs := [({ outputs := [(5000000000, Core.other)] : Core.Tx }.id, 0)], outputs := [(tag, Core.vault)] }

private def top (cursor : IO.Ref S25Runtime.Cursor) : IO (Option Nat) :=
  return (← cursor.get).anchors.head?.map (·.height)

/-- CNF-89: the watch starts 144 blocks below the tip it is given and reads nothing lower, resumes above
    the newest block still active, and starts again when none is. -/
private def watchStart (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let m ← Core.Model.create 1000 fun height => if height == 855 || height == 856 then [theft height] else []
  let rt ← runtime service m.client
  let cursor ← IO.mkRef (S25Runtime.Cursor.create (← m.tip))
  let pass := do
    Core.put m.log #[]
    let again ← job (rt.watchPass cursor ·)
    let blocks ← m.chain.get
    let read := (← m.log.get).toList.filter (·.startsWith "getblock [")
    let first := read.head?.bind fun line => blocks.find? fun block => line == s!"getblock [{Core.shown block.anchor.hash},3]"
    return (again, first.map (·.anchor.height), read.length)
  let alerts := return (← snapshot service).alerts.length
  check ((← pass) == (true, some 856, 144)) "S25 watch did not start 144 blocks below the tip"
  check ((← alerts) == 1) "S25 watch missed a spend at its start height or told of one below it"
  m.mine [theft 1]
  check ((← pass) == (false, some 1000, 2) && (← alerts) == 2) "S25 watch missed a spend in the next block"
  -- Three blocks are replaced, and the spend lands again lower down.
  m.shorten 998
  m.mine [theft 2] (tag := 1)
  for _ in [:3] do m.mine (tag := 1)
  check ((← pass) == (false, some 999, 4) && (← alerts) == 3 && (← top cursor) == some 1002)
    "S25 watch did not resume above the last block still active"
  -- 101 blocks are remembered, so 100 replaced ones cost no more than themselves.
  m.shorten 902
  for _ in [:101] do m.mine (tag := 2)
  check ((← pass) == (false, some 903, 101)) "S25 watch did not resume below 100 replaced blocks"
  m.shorten 890
  for _ in [:113] do m.mine (tag := 3)
  check ((← pass) == (true, some 856, 144)) "S25 watch did not start again at its start height"
  check (!(← pass).1) "S25 watch did not catch up"
  -- The chain is shorter now, and the lookback is below the start height.
  m.shorten 700
  for height in [701:751] do m.mine (if height == 720 then [theft 3] else []) (tag := 4)
  let before ← alerts
  check ((← pass) == (true, some 606, 144) && (← pass) == (false, some 750, 1) && (← alerts) == before + 1)
    "S25 watch did not start again below a shorter tip"
  -- A block that the backend lost is off the chain, and a failed read proves nothing.
  let kept ← cursor.get
  Core.put m.fault fun _ _ => return some (.error .transport)
  check (!(← pass).1 && (← cursor.get) == kept) "S25 watch moved on a failed read"
  Core.put m.fault fun _ _ => pure none
  cursor.set { kept with anchors := ⟨750, 33⟩ :: kept.anchors.tail }
  check ((← pass) == (false, some 750, 1) && (← cursor.get) == kept) "S25 watch stopped at a block its backend lost"

/-- WTC-14: on a chain shorter than the lookback the watch includes genesis. The chain then grows by
    many passes, with one failed block read in every 300. Each pass covers at most 144 blocks and keeps
    them, and a spend in an early pass alerts before the last pass ends. -/
private def watchPasses (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let m ← Core.Model.create 1000 fun height => if height == 10 || height == 900 then [theft height] else []
  let failures ← IO.mkRef 0
  Core.put m.fault fun method _ => do
    unless method == "getblock" && (← m.count "getblock [") % 300 == 0 do return none
    failures.modify (· + 1)
    return some (.error .transport)
  let rt ← runtime service m.client
  let cursor ← IO.mkRef (S25Runtime.Cursor.create ⟨100, 0⟩)
  let next := return (← top cursor).elim 0 (· + 1)
  let mut passes := 0
  while (← next) ≤ 1000 && passes < 20 do
    passes := passes + 1
    let before ← next
    let failed ← failures.get
    let again ← job (rt.watchPass cursor ·)
    let after ← next
    check (after == (if (← failures.get) == failed then min 1001 (before + 144) else before) &&
      again == (before < after && after ≤ 1000)) s!"S25 watch pass from {before} ended at {after}"
    if 144 ≤ after then
      check ((← snapshot service).alerts.length == (if after ≤ 900 then 1 else 2)) "S25 watch did not alert with the pass that found the spend"
  check ((← cursor.get).anchors.head? == some (← m.tip) && (← cursor.get).anchors.length == 101 &&
    passes == 7 + (← failures.get) && 3 ≤ (← failures.get)) s!"S25 watch from genesis took {passes} passes"

/-- CNF-89: chains A and B share every block through `fork` and only B spends a vault coin. A pass
    captures A's tip. The backend shows one chain for the scan, one for the comparison with the
    captured tip and one afterwards. -/
private def watchReturn (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let height := 200
  let chains := fun (fork : Nat) => do
    let m ← Core.Model.create height
    let a ← m.chain.get
    m.shorten fork
    for at_ in [fork + 1:height + 1] do
      m.mine [theft at_] (tag := 1)
    return (m, a, ← m.chain.get)
  -- Below the tip a range from 10 ends at 154. `true` is chain B.
  for (name, first, fork, scan, compared, after) in [
      ("a fork that left before the tip comparison", 100, 150, true, false, false),
      ("a fork that came back after the tip comparison", 100, 150, true, false, true),
      ("a fork that left a range below the tip", 10, 150, true, false, false),
      ("a fork from below the cursor", 50, 40, true, false, true),
      ("a replaced tip above the range", 10, 160, false, true, true)] do
    let (m, a, b) ← chains fork
    let use := fun forked => Core.put m.chain (if forked then b else a)
    use false
    let stage ← IO.mkRef 0
    Core.put m.fault fun method params => do
      if method == "getblockhash" then
        let stands ← stage.get
        if stands == 0 && params == s!"[{first + 1}]" then
          Core.put stage 1
          use scan
        else if stands == 1 && params == s!"[{height}]" && (← m.count "getblock [") == min 144 (height - first) then
          Core.put stage 2
          use compared
        else if stands == 2 then use after
      return none
    let rt ← runtime service m.client
    let held : S25Runtime.Cursor := { start := first, anchors := [a[first]!.anchor] }
    let cursor ← IO.mkRef held
    let again ← job (rt.watchPass cursor ·)
    check (!again && (← cursor.get) == held && (← snapshot service).alerts.isEmpty)
      s!"S25 watch kept a pass over {name}"
  -- A block that arrives on top keeps the pass and is the next one's.
  let (m, _, b) ← chains 150
  Core.put m.fault fun method params => do
    if method == "getblockhash" && params == "[120]" then m.mine
    return none
  let cursor ← IO.mkRef ({ start := 100, anchors := [b[100]!.anchor] } : S25Runtime.Cursor)
  let again ← job ((← runtime service m.client).watchPass cursor ·)
  check (!again && (← cursor.get).anchors.head? == some b[height]!.anchor && (← snapshot service).alerts.length == 50)
    "S25 watch dropped a pass for a block on top"

/-- Every fixture in order, or only the one named. -/
def run (directory : String) (only : Option String := none) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  if let some mode := only then
    if mode == "latch-write" || mode == "latch-sync" then
      escapeLatchFailure dir mode
      return 0
  let fixtures : List (String × (System.FilePath → IO Unit)) := [
    ("hot", hot), ("stale", stale), ("escape", escape), ("settlement", settlement),
    ("watched-coverage", watchedCoverage), ("ancestry", ancestry), ("replacement", replacement), ("release", release),
    ("delivery", delivery), ("exports-last", exportsLast), ("release-settlement", releaseSettlement), ("watch-start", watchStart), ("watch-passes", watchPasses), ("watch-return", watchReturn)]
  for (name, fixture) in fixtures do
    if only.all (· == name) then fixture dir
  IO.println "S25 assembly, handoff and settlement fixtures passed"
  return 0

/-- Loopback Bitcoin Core answers both mempool checks, then one submission: `broadcast`
    and `refused` answer it; in `race`, poison lands inside the fence after its last
    poison read. -/
def live (directory endpoint mode : String) : IO UInt32 := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, view) ← openHot (System.FilePath.mk directory) clock [(0, 15), (2, 14)]
  let client := Rpc.localCore endpoint ""
  let base := S25Assembly.guarded service.shared client endpoint "" (fun _ => pure none)
  let race := mode == "race"
  let port := { base with
    submit := fun bytes fence => base.submit bytes fun write => fence do
      if race then service.shared.poisonLatch
      write }
  let some id ← propose service port c view | throw (IO.userError "S25 live proposal was refused")
  let result ← handoff service port id view
  let state ← snapshot service
  if race || mode == "stale" || mode == "resident" then
    check (result.isNone && state.effectJournal.handoffs.isEmpty && !exposed state c)
      s!"S25 {mode} recorded a handoff"
  else
    let answer := if mode == "broadcast" then S25.BackendResult.broadcast else .refused
    check (result == some answer && exposed state c && resident state c (·.wasBroadcast == (mode == "broadcast")))
      s!"S25 live {mode} handoff was recorded wrongly"
  ready
  return 0

/-- A due below-floor Escape against a real loopback listener. Only the `honest` one proves the
    credential for this session and returns its receipt. -/
def operator (directory endpoint auth mode : String) : IO UInt32 := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, deadline) ← dueEscape (System.FilePath.mk directory) clock
  clock.set (deadline + 6, 76)
  let view ← escapeView service c
  let probe ← Probe.new
  let port := { probe.port (some .belowFee) .refused (rate := some 50000) with
    openOperator := S25Operator.openOperator service.shared (some { endpoint, credential := (Verifier.hexDecode auth).getD .empty, recipient := 70 }) }
  let proposed ← propose service port c view
  let result ← match proposed with
    | some id => handoff service port id view
    | none => pure none
  let state ← snapshot service
  if mode == "impostor" || mode == "replay" then
    check (result.isNone && state.effectJournal.proposals.isEmpty && state.effectJournal.handoffs.isEmpty)
      s!"S25 unproven escape operator recorded as an export: {mode}"
  else
    let some id := proposed | throw (IO.userError "S25 proven escape operator was refused")
    let answer := if mode == "honest" then S25.BackendResult.broadcast
      else if mode == "declined" then .refused else .unknown
    check (result == some answer && state.effectJournal.results == [(id, answer)] &&
      state.effectJournal.handoffs == [(id, .exportParent 70)])
      s!"S25 escape operator reply recorded wrongly: {mode}"
  return 0

end Tests.NodeTest.S25Assembly
