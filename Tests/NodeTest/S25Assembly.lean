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
    (beforeFence : IO Unit := pure ()) (session : Option S25.OperatorSession := none) : S25Assembly.Port :=
  let write := fun (fence : Http.WriteFence) => do
    beforeFence
    let sent ← fence started
    if sent.isSome then probe.writes.modify (· + 1)
    return sent.isSome
  { accepts := fun _ _ => pure accepted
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
  let short := { view with standaloneRate := some 1000 }
  check ((← propose service (probe.port (some .belowFee) .refused) c short).isNone && (← probe.opened.get).isEmpty)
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

private def escapeView (service : S25Ingress.Service) (c : S25.Candidate) (rate : Nat) : IO S25.ChainView := do
  let view ← directView service c
  return { view with packageChecked := true, standaloneRate := some rate
                     preWitness := some ⟨c.gen, c.checked, view.stamp⟩ }

/-- A Duress pair with a quorum on its Escape, ticked at `T`. -/
private def dueEscape (dir : System.FilePath) (clock : IO.Ref (Nat × Nat)) :
    IO (S25Ingress.Service × S25.Candidate × Nat) := do
  let service ← fixture dir (source := some (fixtureClock clock))
  sent service dir "duress.json"
  check ((← send service dir "alternate.channel" true).status == 200) "S25 Escape Carrier did not open"
  let c ← candidate service .escape
  remote service c 2 14
  let deadline := (← snapshot service).overlayDeadline
  clock.set (deadline, 70)
  IO.ofExcept (← IO.wait (← Locks.spawn service.shared.deadlineTick))
  return (service, c, deadline)

private def escape (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, deadline) ← dueEscape dir clock
  let probe ← Probe.new
  let standalone ← escapeView service c 4
  let some first ← propose service (probe.port (some .accepted) .broadcast) c standalone
    | throw (IO.userError "S25 standalone Escape proposal was refused")
  check ((← handoff service (probe.port (some .accepted) .broadcast) first standalone) == some .broadcast)
    "S25 standalone Escape did not broadcast"
  let sent ← snapshot service
  check (sent.lockedDown && sent.effectJournal.handoffs == [(first, .broadcast)] && resident sent c (!·.wasBroadcast))
    "S25 standalone Escape handoff was not recorded apart from its answer"

  -- Below the standalone floor, only a past-horizon export to an authenticated session.
  let session : S25.OperatorSession := ⟨service.shared.config.policy.wallet, 70, c.checked.txid, .loopback, true, true⟩
  let cpfp ← escapeView service c 50
  let opening := fun session => probe.port (some .belowFee) .broadcast (session := session)
  let exporter := opening (some session)
  clock.set (deadline + 6, 76)
  check ((← propose service (probe.port (some .refused) .broadcast (session := some session)) c cpfp).isNone)
    "S25 Escape rejected for another reason became a CPFP export"
  clock.set (deadline + 5, 75)
  check ((← propose service exporter c cpfp).isNone) "S25 Escape exported at the local horizon"
  check ((← probe.opened.get).isEmpty) "S25 escape operator was contacted without a due fee shortfall"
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

private def runtime (service : S25Ingress.Service) (client : Rpc.Client) : IO S25Runtime.Runtime := do
  return {
    shared := service.shared, service, reads := ← S25Http.create service.shared, client
    port := S25Assembly.core client client (fun _ => pure none)
    identity := service.identity, channelKey := ← scalar 12,
    limits := ⟨1, [], "", 4096, 1024, 64 * 1024 * 1024, 600, 64, 65536, 5⟩,
    witness := [0x51], partialWaits := ← IO.mkRef []
    vault := ← VaultCache.create client (.create .empty 0 ⟨#[0x51]⟩) }

/-- Bitcoin Core over JSON-RPC batches. `answer` maps a method and its params to a
    result; an unknown call fails the request. Every call is logged in order. -/
private def coreFixture (answer : String → Json → Option String) (log : IO.Ref (List String)) :
    Rpc.Client := Id.run do
  let post := fun (body : ByteArray) => (do
    let .ok (.arr calls) := Json.parse (String.fromUTF8! body) | throw .malformed
    let rows ← calls.mapM fun call => do
      let some (.str method) := field call ["method"] | throw Http.Failure.malformed
      let some args := field call ["params"] | throw Http.Failure.malformed
      let some id := field call ["id"] | throw Http.Failure.malformed
      log.modify (· ++ [s!"{method} {args.compress}"])
      let some reply := answer method args | throw Http.Failure.malformed
      return "{\"jsonrpc\":\"2.0\",\"id\":" ++ id.compress ++ ",\"result\":" ++ reply ++ "}"
    return ("[" ++ String.intercalate "," rows.toList ++ "]").toUTF8 : Http.Call ByteArray)
  return { now := pure 0, post := fun _ body _ _ _ => post body, long := fun _ body _ _ => post body }

private def txout (value : String) (confirmations : Nat) : String :=
  s!"\{\"value\":{value},\"confirmations\":{confirmations},\"scriptPubKey\":\{\"hex\":\"51\"}}"

/-- WTC-10: the Escape denominator is the vault's unspent outputs at one tip and
    mempool sequence. A confirmed coin spent in the mempool is gone; an output of an
    authorized mempool transaction is counted. -/
private def watchedCoverage (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, hot, _) ← openHot dir clock []
  let escape ← candidate service .escape
  let some target := escape.checked.inputFacts.head? | throw (IO.userError "S25 target fixture input")
  -- A confirmed vault coin that an authorized Refresh in the mempool spends into vault change.
  let spent : S25.InputFact := { target with point := ⟨target.point.txid + 1, 0⟩, amount := 5500 }
  let parentTx : S25.UnsignedTx := { hot.checked.tx with
    inputs := [⟨spent.point, 0xfffffffd⟩], outputs := [⟨[0x51], 5000⟩] }
  let cfg := service.shared.config
  let some signature := Secret.signShare (← scalar 1) (Encoding.be 32 (cfg.crypto.signingMessage parentTx spent 0))
    | throw (IO.userError "S25 watched fixture user signature")
  let raw : S25.RawMember := {
    bytes := [], tx := parentTx, facts := [spent], userSigs := [signature]
    sizeLower := 100, sizeUpper := 200, retainedBytes := 500 }
  let .ok parent := S25.checkedMember cfg 1200 .refresh raw [⟨spent, some 100⟩] []
    | throw (IO.userError "S25 watched fixture parent was refused")
  let display := BackendJson.display
  for authorized in [false, true] do
    if authorized then
      let _ ← channel service fun state env =>
        let history := { state.retainedHistory with accepted := state.retainedHistory.accepted ++ [parent] }
        S25.Node.step cfg { state with retainedHistory := history } env .pending
    let log ← IO.mkRef []
    let client := coreFixture (log := log) fun method args =>
      let first := (args.getArrVal? 0).toOption
      match method with
      | "getblockchaininfo" => some s!"\{\"blocks\":1,\"bestblockhash\":\"{display 17}\"}"
      | "getmempoolinfo" => some "{\"mempoolminfee\":0.00001000,\"minrelaytxfee\":0.00001000}"
      | "getrawmempool" =>
        some s!"\{\"txids\":[\"{display parent.txid}\"],\"mempool_sequence\":1}"
      | "scantxoutset" =>
        let row := fun (fact : S25.InputFact) (amount : String) =>
          s!"\{\"txid\":\"{display fact.point.txid}\",\"vout\":{fact.point.index},\"amount\":{amount}," ++
            "\"scriptPubKey\":\"51\",\"height\":1}"
        some s!"\{\"success\":true,\"height\":1,\"bestblock\":\"{display 17}\",\"unspents\":[{row target "0.00010000"},{row spent "0.00005500"}]}"
      | "gettxout" =>
        if first == some (toJson (display spent.point.txid)) then some "null"
        else if first == some (toJson (display parent.txid)) then some (txout "0.00005000" 0)
        else some (txout "0.00010000" 1)
      | "getblockhash" => some s!"\"{display 17}\""
      | _ => none
    let rt ← runtime service client
    let state ← snapshot service
    -- WTC-5: without a cache at the tip the read refuses and scans nothing.
    check (!(← rt.view state escape).chain.fresh && !(← log.get).any (·.startsWith "scantxoutset"))
      "S25 Escape read served without a cache or scanned"
    rt.vault.refresh
    for job in ← rt.vault.running do IO.wait job
    rt.vault.refresh
    log.set []
    let view := (← rt.view state escape).chain
    check (!(← log.get).any (·.startsWith "scantxoutset")) "S25 Escape read scanned"
    let moved := coreFixture (log := log) fun method args => match method with
      | "getblockchaininfo" => some s!"\{\"blocks\":2,\"bestblockhash\":\"{display 18}\"}"
      | "getmempoolinfo" => some "{\"mempoolminfee\":0.00001000,\"minrelaytxfee\":0.00001000}"
      | "getrawmempool" => some "{\"txids\":[],\"mempool_sequence\":1}"
      | "gettxout" =>
        some (if (args.getArrVal? 0).toOption == some (toJson (display spent.point.txid)) then "null" else txout "0.00010000" 2)
      | _ => none
    check (!(← ({ rt with client := moved } : S25Runtime.Runtime).view state escape).chain.fresh)
      "S25 Escape read served a cache behind the tip"
    let expected := if authorized then 15000 else 10000
    check (view.fresh && state.protectedValue escape.checked view == some expected &&
      state.escapeCoverageOk cfg escape.checked view == !authorized)
      s!"S25 Escape coverage {if authorized then "omitted an authorized mempool vault output"
        else "counted a vault coin spent in the mempool"}"

/-- SPN-33: a checked mempool spender of a Hold's inputs settles it, with or
    without a local proposal. -/
private def releaseSettlement (dir : System.FilePath) : IO Unit := do
  let clock ← IO.mkRef (1000, 10)
  let (service, c, _) ← openHot dir clock []
  clock.set (1000, 10)
  let tx := { c.checked.tx with locktime := 1 }
  let txid := BackendJson.display (CoreTransaction.txid tx)
  let log ← IO.mkRef []
  let client := coreFixture (log := log) fun method args =>
    match method with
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

/-- WTC-11/12: after a reorganization the watch walks the stale cursor's own
    parents back to the active chain, scans every active block from there, and
    refuses a range whose blocks do not link. -/
private def watchFork (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  let raw := "0100000001" ++ BackendJson.display 0 ++ "ffffffff00ffffffff0101000000000000000000000000"
  let .ok coinbase := Backend.parseRaw ((hexDecode raw).getD .empty)
    | throw (IO.userError "S25 watch fixture coinbase")
  let block := fun (height parent : Nat) =>
    let le := BackendJson.le
    let header := le 4 1 ++ le 32 parent ++ le 32 coinbase.id ++ le 4 height ++ le 4 0x207fffff ++ le 4 0
    let id := BackendJson.fromLE (doubleSha256 header)
    let hash := BackendJson.display id
    let prev := BackendJson.display parent
    let root := BackendJson.display coinbase.id
    let tx := s!"\{\"txid\":\"{root}\",\"hex\":\"{raw}\",\"vin\":[\{}]}"
    (id, s!"\{\"height\":{height},\"hash\":\"{hash}\",\"previousblockhash\":\"{prev}\",\"merkleroot\":\"{root}\",\"versionHex\":\"00000001\",\"bits\":\"207fffff\",\"time\":{height},\"nonce\":0,\"tx\":[{tx}]}")
  -- Active chain 10 → one → two; the cursor sits on the stale branch 10 → 21 → 22.
  let (activeOne, blockOne) := block 1 10
  for broken in [true, false] do
    let (activeTwo, blockTwo) := block 2 (if broken then 21 else activeOne)
    let hash := fun id => (toJson (BackendJson.display id)).compress
    let log ← IO.mkRef []
    let client := coreFixture (log := log) fun method args =>
      let param := (args.getArrVal? 0).toOption
      match method with
      | "getblockchaininfo" => some s!"\{\"blocks\":2,\"bestblockhash\":{hash activeTwo}}"
      | "getblockhash" =>
        if param == some (toJson (0 : Nat)) then some (hash 10)
        else if param == some (toJson (1 : Nat)) then some (hash activeOne)
        else if param == some (toJson (2 : Nat)) then some (hash activeTwo)
        else none
      | "getblockheader" =>
        if param == some (toJson (BackendJson.display 22)) then
          some s!"\{\"height\":2,\"hash\":{hash 22},\"previousblockhash\":{hash 21},\"confirmations\":-1}"
        else if param == some (toJson (BackendJson.display 21)) then
          some s!"\{\"height\":1,\"hash\":{hash 21},\"previousblockhash\":{hash 10},\"confirmations\":-1}"
        else none
      | "getblock" =>
        if param == some (toJson (BackendJson.display activeOne)) then some blockOne
        else if param == some (toJson (BackendJson.display activeTwo)) then some blockTwo
        else none
      | _ => none
    let rt ← runtime service client
    let old : Backend.Anchor := ⟨2, 22⟩
    let cursor ← IO.mkRef old
    let again ← job (rt.watchPass cursor ·)
    let scanned := (← log.get).any (· == s!"getblock [{hash activeOne},3]")
    if broken then
      check (!again && (← cursor.get) == old) "S25 vault watch accepted a disconnected block range"
    else
      check (scanned && !again && (← cursor.get) == ⟨2, activeTwo⟩)
        "S25 vault watch skipped an active block below a reorganized cursor"

/-- WTC-14: from genesis with one failed block read in every 300, each pass covers at most 144 blocks
    and keeps them, and a spend in an early pass alerts before the last pass ends. -/
private def watchGenesis (dir : System.FilePath) : IO Unit := do
  let service ← fixture dir
  -- The fixture's vault script is the scripted chain's other script, so this spends a vault coin.
  let spend := fun (height : Nat) => ({ inputs := [({ outputs := [(5000000000, Core.other)] : Core.Tx }.id, 0)]
                                        outputs := [(height, Core.vault)] } : Core.Tx)
  let m ← Core.Model.create 1000 fun height => if height == 10 || height == 900 then [spend height] else []
  let failures ← IO.mkRef 0
  Core.put m.fault fun method _ => do
    unless method == "getblock" && (← m.count "getblock [") % 300 == 0 do return none
    failures.modify (· + 1)
    return some (.error .transport)
  let rt ← runtime service m.client
  let some first := (← m.chain.get)[0]? | throw (IO.userError "S25 watch genesis fixture")
  let cursor ← IO.mkRef first.anchor
  let mut passes := 0
  while (← cursor.get).height < 1000 && passes < 20 do
    passes := passes + 1
    let before := (← cursor.get).height
    let failed ← failures.get
    let again ← job (rt.watchPass cursor ·)
    let after := (← cursor.get).height
    check (after == (if (← failures.get) == failed then min 1000 (before + 144) else before) &&
      again == (before < after && after < 1000)) s!"S25 watch pass from {before} ended at {after}"
    if 144 ≤ after then
      check ((← snapshot service).alerts.length == (if after < 900 then 1 else 2)) "S25 watch did not alert with the pass that found the spend"
  check ((← cursor.get) == (← m.tip) && passes == 7 + (← failures.get) && 3 ≤ (← failures.get))
    s!"S25 watch from genesis took {passes} passes"
  -- The backend has lost the cursor's block.
  Core.put m.fault fun _ _ => pure none
  cursor.set ⟨500, 33⟩
  let _ ← job (rt.watchPass cursor ·)
  check ((← cursor.get).height == 144) "S25 watch stopped at a block its backend lost"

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
      m.mine [{ inputs := [({ outputs := [(5000000000, Core.other)] : Core.Tx }.id, 0)], outputs := [(at_, Core.vault)] }] (tag := 1)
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
    let cursor ← IO.mkRef a[first]!.anchor
    let again ← job (rt.watchPass cursor ·)
    check (!again && (← cursor.get) == a[first]!.anchor && (← snapshot service).alerts.isEmpty)
      s!"S25 watch kept a pass over {name}"
  -- A reorganization of more than 100 blocks starts again from genesis.
  let (m, a, b) ← chains 40
  Core.put m.chain a
  let cursor ← IO.mkRef b[190]!.anchor
  let again ← job ((← runtime service m.client).watchPass cursor ·)
  check (again && (← cursor.get) == a[144]!.anchor) "S25 watch did not start again after a deep reorganization"
  -- A block that arrives on top keeps the pass and is the next one's.
  let (m, _, b) ← chains 150
  Core.put m.fault fun method params => do
    if method == "getblockhash" && params == "[120]" then m.mine
    return none
  let cursor ← IO.mkRef b[100]!.anchor
  let again ← job ((← runtime service m.client).watchPass cursor ·)
  check (!again && (← cursor.get) == b[height]!.anchor && (← snapshot service).alerts.length == 50)
    "S25 watch dropped a pass for a block on top"

/-- Every fixture in order, or only the one named. -/
def run (directory : String) (only : Option String := none) : IO UInt32 := do
  let dir := System.FilePath.mk directory
  let fixtures : List (String × (System.FilePath → IO Unit)) := [
    ("hot", hot), ("stale", stale), ("escape", escape), ("settlement", settlement),
    ("watched-coverage", watchedCoverage), ("release-settlement", releaseSettlement),
    ("watch-fork", watchFork), ("watch-genesis", watchGenesis), ("watch-return", watchReturn)]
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
  let view ← escapeView service c 50
  let probe ← Probe.new
  let port := { probe.port (some .belowFee) .refused with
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
