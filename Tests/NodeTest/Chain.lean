import Tests.NodeTest.Core
import Operator.Inventory

/-! Long chain operations against the scripted backend: the cache refresher, the descriptor wallet
    and the operator's inventory. -/

namespace Tests.NodeTest.Chain

open Node Node.Http Tests.NodeTest.Core

private def minute : Nat := 60000
private def hour : Nat := 60 * minute
private def undoLimit : Nat := 100

/-- The first coinbase pays for every deposit. -/
private def purse : Backend.Point := (({ outputs := [(5000000000, other)] } : Tx).id, 0)

private def deposit (tag amount : Nat) : Tx := { inputs := [purse], outputs := [(amount, vault)], tag }

private def spend (tx : Tx) (tag : Nat) (change : List Nat := []) : Tx :=
  { inputs := [(tx.id, 0)], outputs := (1, other) :: change.map (·, vault), tag }

private def early : Tx := deposit 1 70000
private def settledCoin : Tx := deposit 2 60000

/-- A chain whose vault holds two coins. -/
private def start (blocks := 20) : IO Model :=
  Model.create blocks fun height => if height == 3 then [early] else if height == 5 then [settledCoin] else []

/-- The `i`-th block to arrive: deposits, a spend of a coin the scan found, a coin made and spent in
    one block, and a coinbase that pays the vault. -/
private def arrive (m : Model) (i : Nat) : IO Unit := do
  let brief := deposit 101 5000
  m.mine (reward := if i == 3 then vault else other) <|
    if i == 1 then [spend early 100 [40000]] else if i == 2 then [brief, spend brief 102]
    else if i % 10 == 0 then [deposit (200 + i) (1000 + i)] else []

structure Bench where
  m : Model
  cache : VaultCache.Handle
  notices : IO.Ref (List String)
  serving : IO.Ref Bool

private def walletHandle : VaultWallet.Handle := .create ⟨#[1]⟩ 0 vault

private def worker (m : Model) (h : VaultWallet.Handle := walletHandle) : IO VaultWallet.Worker :=
  return ⟨m.client, h, ← IO.mkRef {}, pure false, fun _ => pure ()⟩

/-- A process of the node over the backend. -/
private def Bench.boot (m : Model) (client := m.client) : IO Bench := do
  let notices ← IO.mkRef []
  let serving ← IO.mkRef false
  return ⟨m, ← VaultCache.create client walletHandle (put serving) fun line => notices.modify (· ++ [line]), notices, serving⟩

private def Bench.pass (b : Bench) : IO Unit := b.m.hold b.cache.refresh

/-- Lets the scan under way end, then runs the next pass. -/
private def Bench.settle (b : Bench) : IO Unit := do
  for job in ← b.cache.running do IO.wait job
  b.pass

private def Bench.state (b : Bench) : IO (String × Option Nat) := do
  let sync ← b.cache.report
  return (sync.state.text, sync.percent)

/-- The cache is at the tip and holds exactly the vault's coins. -/
private def Bench.current (b : Bench) (label : String) : IO Unit := do
  let some held ← b.cache.held | throw (IO.userError s!"{label}: no cache")
  check (held.anchor == (← b.m.tip) && Model.coins.sorted held.coins == (← b.m.coins)) s!"{label}: the cache is not the vault at the tip"
  check ((← b.state) == ("ready", none)) s!"{label}: not ready"

private def scans (m : Model) : IO Nat := return (← m.starts "scantxoutset").length

private def longScan : IO Unit := do
  let b ← Bench.boot (← start)
  put b.m.fate fun _ _ => { lasts := 12 * hour }
  for i in [:70] do b.m.at ((i + 1) * 10 * minute) (arrive b.m i)
  let seen ← IO.mkRef none
  b.m.at (6 * hour + 1) do
    b.cache.refresh
    put seen (some (← b.state, (← b.cache.held).isNone))
  check ((← b.state) == ("never_synced", none)) "first state"
  b.pass
  check ((← b.state) == ("scanning", none)) "scan state without progress"
  b.settle
  check ((← seen.get) == some (("scanning", some 50), true)) "scan state in the middle"
  b.current "a scan of twelve hours"
  check ((← scans b.m) == 1) "arrivals cost another scan"
  check (← b.cache.state).seed.isSome "a scan behind the tip did not seed the wallet"

private def lostReplies : IO Unit := do
  -- The connection of the scan is lost. The backend goes on, and its result is nobody's.
  let b ← Bench.boot (← start)
  put b.m.fate fun _ nth => if nth == 0 then { lasts := 3 * hour, drop := some hour } else { lasts := hour }
  b.m.at (2 * hour) do
    check ((← b.state) == ("scanning", none) && (← b.cache.held).isNone) "a lost scan was taken from its status"
  b.pass
  b.settle
  b.current "a lost scan reply"
  let [_, second] ← b.m.starts "scantxoutset" | throw (IO.userError "a lost scan reply did not start one new scan")
  check (3 * hour ≤ second && second ≤ 3 * hour + 2 * minute) "the new scan did not wait for the old one"
  -- Two hours of unanswered progress reads say nothing about the scan.
  let b ← Bench.boot (← start)
  put b.m.fate fun _ _ => { lasts := 3 * hour }
  put b.m.fault fun _ params => return if params.startsWith "[\"status" && (← b.m.clock.get) < 2 * hour then some (.error .timeout) else none
  b.pass
  b.settle
  b.current "a scan without progress reads"
  check ((← scans b.m) == 1 && (← b.notices.get).isEmpty) "unanswered progress reads ended or blamed the scan"

private def stalls : IO Unit := do
  for (still, warned) in [(9, false), (30, true)] do
    let b ← Bench.boot (← start)
    put b.m.fate fun _ _ => { lasts := 2 * hour, frozen := (hour, hour + still * minute) }
    b.m.at (hour + still * minute - 1) do
      check ((← b.state).1 == if warned then "stalled" else "scanning") s!"state after {still} still minutes"
    b.m.at (hour + 45 * minute) do check ((← b.state).1 == "scanning") "an advance did not end the stall"
    b.pass
    b.settle
    b.current "a scan that stood still"
    check ((← scans b.m) == 1 && (← b.notices.get).length == if warned then 1 else 0) "a stall ended the scan or was not told once"
  -- The backend ends two scans without a reply. Each is given up after its window, the second doubled.
  let b ← Bench.boot (← start)
  put b.m.fate fun _ nth => { lasts := hour, silent := nth < 2 }
  b.m.at (2 * hour) do check (← b.cache.held).isNone "a silent scan was taken as a result"
  b.pass
  b.settle
  b.current "silent connections"
  let [_, second, third] ← b.m.starts "scantxoutset" | throw (IO.userError s!"silent scans were not started again: {← b.m.starts "scantxoutset"}")
  let near := fun (time minutes : Nat) => minutes * minute ≤ time && time ≤ (minutes + 1) * minute
  check (near second 70 && near (third - second) 80) "the stall window did not hold or double"

/-- The first `count` scan replies have no boolean `success`. -/
private def odd (m : Model) (count : Nat) (instead : String) : Rpc.Client :=
  { m.client with long := fun path body limit closed => do
      let nth ← scans m
      let reply ← m.client.long path body limit closed
      return if count ≤ nth then reply else ((String.fromUTF8! reply).replace "\"success\":true" instead).toUTF8 }

private def oddReplies : IO Unit := do
  for instead in ["\"done\":true", "\"success\":1"] do
    let m ← start
    let b ← Bench.boot m (odd m 8 instead)
    m.at 1500 do check ((← b.state) == ("stalled", none) && (← b.cache.held).isNone) "a malformed scan reply was not reported"
    b.pass
    b.settle
    b.current "malformed scan replies"
    let begun ← m.starts "scantxoutset"
    check ((begun.zip begun.tail).map (fun (a, b) => (b - a) / 1000) == [2, 3, 5, 9, 17, 33, 61, 61])
      s!"malformed scan replies were retried at {begun}"
    let m ← start
    let .error said ← (Operator.Core.inventory { client := odd m 1 instead } vault).run
      | throw (IO.userError "a malformed scan reply gave an inventory")
    check ((said.splitOn "scantxoutset failed: a reply outside its shape").length > 1 && (← scans m) == 1)
      s!"a malformed scan reply: {said}"

/-- CNF-91: replaced blocks above the cache are undone with their own data. The oldest one makes and
    spends a coin, spends a coin from below, and pays its coinbase to the vault. -/
private def undone : IO Unit := do
  let boot := fun (depth : Nat) => do
    let m ← start
    m.mine (reward := vault)
    let brief := deposit 101 5000
    m.mine [brief, spend brief 102, spend early 103] (reward := vault)
    for i in [1:depth] do m.mine [deposit (300 + i) (10 + i)]
    let b ← Bench.boot m
    b.pass
    b.settle
    b.current "a cache before a reorganization"
    let replaced := (← m.chain.get).toList.reverse.take depth
    m.shorten 21
    put m.log #[]
    return (b, replaced.map fun block => s!"getblock [{shown block.anchor.hash},3]")
  for depth in [1, 2, 100, 101] do
    let (b, replaced) ← boot depth
    for _ in [:depth + 1] do b.m.mine (tag := 1)
    b.pass
    let read := (← b.m.log.get).toList.filter (·.startsWith "getblock [")
    if depth ≤ undoLimit then
      check ((← b.cache.held).map (Model.coins.sorted ·.coins) == some (← b.m.coins)) s!"undone blocks left another inventory: {depth}"
      b.current s!"{depth} replaced blocks"
      check ((← scans b.m) == 0 && read.length == 2 * depth + 1 && read.take depth == replaced) s!"replaced blocks were not undone by hash, or cost a scan: {depth}"
    else
      check (read == replaced.take undoLimit) "more than 100 blocks were undone"
      b.settle
      b.current "101 replaced blocks"
      check ((← scans b.m) == 1) "101 replaced blocks did not cost one scan"
  -- A block or a prevout that the backend lacks, and a common block replaced once it was found active.
  for (name, spoil) in ([
      ("a missing block", fun _ block call => return if call == s!"getblock [{shown block.anchor.hash},3]" then some (.error (.rpc (-5))) else none),
      ("a missing prevout", fun m block call => do
        unless call == s!"getblock [{shown block.anchor.hash},3]" do return none
        return some (.ok ((← Core.fullBlock m block).replace "\"prevout\"" "\"other\""))),
      ("a replaced common block", fun m _ call => do
        if call == "getblockhash [21]" && (← m.count call) == 2 then
          m.shorten 20
          m.mine (tag := 2)
        return none)] : List (String × (Model → Mined → String → IO (Option (Except Failure String))))) do
    let (b, _) ← boot 1
    let some block := (← b.m.known.get).values.find? (·.anchor.height == 22) | throw (IO.userError "no replaced block")
    let before := (← b.cache.held).map (·.anchor)
    put b.m.fault fun method params => spoil b.m block s!"{method} {params}"
    b.pass
    check ((← b.cache.held).map (·.anchor) == before && !(← b.cache.report).current) s!"a disconnected state was served after {name}"
    b.settle
    b.current name
    check ((← scans b.m) == 1) s!"{name}: not one scan"
  -- One read of a replaced block gets no answer. The next pass repairs the cache while the scan that
  -- the first one asked for still runs. When no read succeeds, that scan supplies the cache.
  for (fromScan, never) in [(false, false), (true, false), (false, true), (true, true)] do
    let label := s!"an unanswered read{if fromScan then " below a replaced scan" else ""}"
    let b ← if fromScan then do
        let b ← Bench.boot (← start 23)
        b.pass
        for job in ← b.cache.running do IO.wait job
        pure b
      else Prod.fst <$> boot 2
    b.m.shorten 21
    for _ in [:3] do b.m.mine (tag := 1)
    put b.m.log #[]
    put b.m.fate fun _ _ => { lasts := 2 * hour }
    let failed ← IO.mkRef false
    put b.m.fault fun method params => do
      let ours := (← b.m.chain.get).any fun block => params == s!"[{shown block.anchor.hash},3]"
      if method != "getblock" || ours || ((← failed.get) && !never) then return none
      put failed true
      return some (.error .timeout)
    b.pass
    check (!(← b.cache.report).current && (← b.cache.running).length == 1) s!"{label}: no scan was asked for"
    b.m.at hour do
      b.cache.refresh
      if never then check (!(← b.cache.report).current) s!"{label}: a disconnected state was served"
      else
        check ((← b.cache.held).map (·.anchor) == some (← b.m.tip)) s!"the repair was not tried again after {label}"
        b.current label
    b.settle
    check ((← b.cache.held).map (·.anchor) == some (← b.m.tip)) s!"no scan replaced a repair that cannot end: {label}"
    b.current label

private def reorgs : IO Unit := do
  -- The scan's own block is replaced: the scan moves the cache, and is none for the wallet.
  for replaced in [true, false] do
    let b ← Bench.boot (← start)
    put b.m.fate fun _ _ => { lasts := 2 * hour }
    b.m.at hour do
      b.m.shorten 17
      if replaced then for _ in [:6] do b.m.mine (tag := 1)
    b.pass
    b.settle
    b.current "a replaced scan block"
    check ((← scans b.m) == 1 && (← b.cache.state).seed.isNone) "a replaced scan block cost a scan or seeded the wallet"
    -- WTC-9: the wallet's first build asks for no scan of its own.
    check (← b.cache.tendWallet (← worker b.m)) "the wallet work was not tried"
    check (!(← b.cache.tendWallet (← worker b.m))) "a first build without a scan did not wait"
    b.pass
    check ((← scans b.m) == 1 && (← b.cache.running).isEmpty) "a first build asked for a scan"
  -- A replaced scan costs no block read beside a current cache, but repairs a held cache whose walk fails.
  for walked in [true, false] do
    let b ← Bench.boot (← start)
    b.pass
    b.settle
    b.m.mine [deposit 400 5000]
    let replaced ← b.m.tip
    let failed ← IO.mkRef false
    put b.m.fault fun method _ => do
      if method != "getblock" || (← failed.get) then return none
      put failed true
      return some (.error .transport)
    put b.m.fate fun _ _ => { lasts := 2 * hour }
    b.m.at hour do
      b.m.shorten 20
      for i in [:3] do b.m.mine [deposit (410 + i) 6000] (tag := 1)
      if walked then
        b.cache.refresh
        b.current "a walk beside a scan of a replaced block"
    b.pass
    for job in ← b.cache.running do IO.wait job
    put failed walked
    put b.m.log #[]
    b.pass
    let read ← b.m.log.get
    if walked then
      check (!read.any (·.startsWith "getblock [")) "a replaced scan was repaired beside a current cache"
    else
      check (read.contains s!"getblock [{shown replaced.hash},3]") "the held cache did not walk back from the replaced scan"
    b.current "a replaced scan beside a held cache"
    check ((← scans b.m) == 0) "a replaced scan beside a held cache cost another"
  -- No answer about the scan's block keeps the scan.
  let b ← Bench.boot (← start)
  b.pass
  let failed ← IO.mkRef false
  put b.m.fault fun method _ => do
    if method != "getblockhash" || (← failed.get) then return none
    put failed true
    return some (.error .transport)
  b.settle
  b.settle
  b.current "an unanswered check"
  check ((← scans b.m) == 1) "an unanswered check discarded the scan"

private def staleCache : IO Unit := do
  let b ← Bench.boot (← start)
  b.pass
  b.settle
  b.m.mine [deposit 300 9]
  -- One block read fails, and a scan of hours starts. The next pass walks beside it.
  let failed ← IO.mkRef false
  put b.m.fault fun method _ => do
    if method != "getblock" || (← failed.get) then return none
    put failed true
    return some (.error .transport)
  put b.m.fate fun _ _ => { lasts := 5 * hour }
  let old ← b.cache.held
  b.m.at hour do
    check ((← b.state) == ("scanning", some 19) && (← b.cache.held).map (·.anchor) == old.map (·.anchor)) "a stale cache hides the scan"
    b.cache.refresh
    b.current "a walk beside a scan"
  b.m.at (4 * hour) do
    for i in [:40] do arrive b.m i
    put b.m.fault fun method _ => return if method == "getblockchaininfo" then some (.error .timeout) else none
    b.cache.refresh
    check ((← b.state).1 == "scanning") "a failed tip check kept the cache ready"
    put b.m.fault fun _ _ => pure none
    b.cache.refresh
    b.current "two walks beside a scan"
  b.pass
  let further ← IO.mkRef 0
  b.m.at (4 * hour + minute) do put further ((← b.cache.held).elim 0 (·.anchor.height))
  for job in ← b.cache.running do IO.wait job
  put b.m.fault fun method _ => return if method == "getblock" then some (.error .transport) else none
  b.pass
  check ((← b.cache.held).any (·.anchor.height == 61) && (← further.get) == 61) "an older scan replaced a further cache"
  check ((← scans b.m) == 2) "scans of a stale cache"

/-- Runs wallet attempts until the history is proved. A `fresh` worker each time is a node that
    restarted after every failure. -/
private def Bench.tend (b : Bench) (fresh := false) : IO Unit := do
  let mut w ← worker b.m
  for _ in [:60] do
    if (← b.cache.state).proved.isSome then return
    if fresh then w ← worker b.m
    unless ← b.cache.tendWallet w do b.settle
  throw (IO.userError "the wallet work did not end")

private def ranges (m : Model) : IO (List String) :=
  return (← m.log.get).toList.filterMap fun line =>
    if line.startsWith "rescanblockchain [" then some (line.drop 17).toString else none

private def walletImport : IO Unit := do
  let m ← start 500
  m.shorten 494
  for i in [:6] do arrive m i
  let b ← Bench.boot m
  -- Lost replies: the registration, the second range and the marker. The third range falls short once.
  -- The fourth is silent.
  put m.fate fun method nth => match method, nth with
    | "importdescriptors", 0 | "importdescriptors", 1 | "rescanblockchain", 1 => { drop := some 500 }
    | "rescanblockchain", 3 => { short := true }
    | "rescanblockchain", 5 => { silent := true }
    | _, _ => {}
  b.pass
  b.settle
  b.tend (fresh := true)
  check ((← ranges m) == ["[3,146]", "[147,290]", "[147,290]", "[291,434]", "[291,434]", "[435,500]", "[435,500]"])
    s!"history ranges {← ranges m}"
  let wallet ← m.wallet.get
  check ((← m.starts "importdescriptors").length == 2 && wallet.descriptors.length == 2 &&
    (wallet.label.splitOn " ").length == 8) s!"wallet registration, marker or plan: {wallet.descriptors} {wallet.label}"
  check (!(← b.serving.get)) "the wallet served before a read"
  m.mine [deposit 400 11]
  b.pass
  b.current "a wallet read"
  check ((← b.serving.get) && (← scans m) == 1 && (← m.count "listunspent") == 1) "the wallet did not serve"
  -- The wallet hides a coin once it knows an unconfirmed spend of it, evicted or not.
  m.wallet.modify ({ · with spending := [(settledCoin.id, 0)] })
  b.pass
  b.current "a coin with an unconfirmed spend"
  check (← b.serving.get) "an unconfirmed spend took the wallet out of use"
  m.wallet.modify ({ · with spending := [], locked := [(settledCoin.id, 0)] })
  b.pass
  b.current "a locked coin"
  check (!(← b.serving.get)) "a locked coin left the wallet in use"
  m.wallet.modify ({ · with locked := [] })
  b.pass
  check (← b.serving.get) "the wallet did not serve after its coin was unlocked"
  put m.fault fun method _ => return if method == "getblockchaininfo" then some (.error .timeout) else none
  b.cache.refresh
  check (!(← b.serving.get)) "a wallet whose backend did not answer served"
  put m.fault fun _ _ => pure none
  b.pass
  -- A wallet that has not processed the tip is out of use, and the walk serves.
  m.mine [deposit 401 12]
  let before ← m.tip
  put m.fault fun method _ => return if method == "listsinceblock" then some (.ok s!"\{\"transactions\":[],\"lastblock\":{shown (before.hash + 1)}}") else none
  b.pass
  b.current "a lagging wallet"
  check (!(← b.serving.get)) "a lagging wallet served"
  put m.fault fun _ _ => pure none
  b.tend
  -- Months offline: the load takes hours, shows no progress, and the blocks missed are proved.
  m.wallet.modify ({ · with loaded := false })
  for i in [:300] do m.mine [deposit (500 + i) (20 + i)]
  put m.fate fun method _ => { lasts := if method == "loadwallet" then 10 * hour else 1000 }
  put m.log #[]
  let b ← Bench.boot m
  b.tend
  check ((← ranges m) == ["[503,646]", "[647,790]", "[791,802]"]) s!"ranges after months offline {← ranges m}"
  b.settle
  b.current "a wallet loaded after months"
  check (← b.serving.get) "the loaded wallet did not serve"
  -- The last checkpoint leaves the chain above the settled block: the wallet waits, the cache does not.
  m.shorten 798
  for i in [:9] do m.mine [deposit (900 + i) (30 + i)] (tag := 1)
  put m.log #[]
  b.pass
  b.settle
  b.current "a reorganized checkpoint"
  check (!(← b.serving.get) && (← b.cache.state).proved.isNone && !(← b.cache.state).latched) "a wallet with a hole served or latched"
  b.tend
  check ((← ranges m) == ["[791,807]"]) s!"ranges after a reorganization {← ranges m}"
  -- Every marker's block leaves the chain: the repair's scan alone moves the cache, at any height.
  let left ← m.chain.get
  m.shorten 480
  for i in [:40] do m.mine [deposit (1000 + i) (40 + i)] (tag := 2)
  let before := (← b.cache.held).map (·.anchor)
  let again ← scans m
  put m.fate fun method _ => { lasts := if method == "scantxoutset" then 2 * hour else 1000 }
  m.at hour do
    -- The chain that the cache stands on returns for one pass, and is not walked.
    let new ← m.chain.get
    put m.chain left
    m.mine
    b.cache.refresh
    put m.chain new
    for i in [:3] do m.mine [deposit (1100 + i) (50 + i)] (tag := 2)
    b.cache.refresh
    check ((← b.cache.held).map (·.anchor) == before && (← b.cache.state).latched) "the held cache moved during a repair"
    -- The scan's block is replaced: this scan ends no repair.
    m.shorten 510
    for i in [:20] do m.mine [deposit (1200 + i) (60 + i)] (tag := 3)
  b.pass
  b.settle
  check ((← b.cache.held).map (·.anchor) == before) "a scan of a replaced block ended a repair"
  b.settle
  check ((← scans m) == again + 2) "a repair did not scan again after a replaced scan"
  b.current "a repair"
  check (!(← b.serving.get) && (← b.cache.state).latched) "a repair ended with its scan"
  b.tend
  b.pass
  b.current "a repaired wallet"
  check ((← b.serving.get) && !(← b.cache.state).latched && (← m.wallet.get).descriptors.length == 3) "the repair did not end"

/-- `WTC-7`: a block that connects during the import's first range spends a coin the wallet does not hold yet.
    During the next range the top stays, is replaced by a longer branch, or leaves with the checkpoint. -/
private def importTip : IO Unit := do
  for (kept, blocks, expected) in [(21, 0, ["[3,20]", "[21,21]"]), (20, 3, ["[3,20]", "[21,21]", "[21,23]"]),
      (19, 0, ["[3,20]", "[21,21]", "[3,19]"])] do
    let m ← start
    let b ← Bench.boot m
    b.pass
    b.settle
    put m.fate fun method nth => { lasts := if method == "rescanblockchain" && nth < 2 then hour else 1000 }
    put m.fault fun method _ => do
      -- The second range has just been asked for: it ends an hour later.
      if method == "getwalletinfo" && (← ranges m).length == 2 && (← m.tip).height == 21 && (← m.events.get).isEmpty then
        m.at minute do
          m.shorten kept
          for i in [:blocks] do m.mine [deposit (300 + i) 9] (tag := 1)
      return none
    m.at (30 * minute) (m.mine [spend early 100 [40000]])
    b.tend
    b.pass
    b.current "a coin spent during the import"
    check ((← ranges m) == expected) s!"an import below a moving tip: {← ranges m}"
    check (← b.serving.get) "the wallet did not serve after a block during the import"

private def states : IO Unit := do
  let table : List (VaultCache.Sync × String × Option Nat) := [
    (⟨true, true, some (.running (some 4))⟩, "ready", none), (⟨true, false, some (.stalled (some 4))⟩, "stalled", some 4),
    (⟨false, false, some .retrying⟩, "stalled", none), (⟨true, false, some (.running (some 4))⟩, "scanning", some 4),
    (⟨true, false, some (.busy (some 4))⟩, "scanning", none), (⟨true, false, none⟩, "catching_up", none), ({}, "never_synced", none)]
  for (sync, state, percent) in table do
    check (sync.state.text == state && sync.percent == percent &&
      sync.notice.startsWith "WARNING: Automatic Escape is unavailable" == (state != "ready")) s!"chain sync state {state}"

/-- The operator's own read, with what it says on the error stream. -/
private def operate (m : Model) : IO (String × Except String Operator.Accepted) :=
  IO.FS.withIsolatedStreams (Operator.Core.inventory { client := m.client } vault).run

/-- The read gives the vault at the tip after `count` scans, and says each of `told` on the way. -/
private def accepts (m : Model) (label : String) (count := 1) (told : List String := []) : IO Unit := do
  let (said, result) ← operate m
  let .ok ⟨height, time, found, block⟩ := result | throw (IO.userError s!"{label}: refused: {said}")
  let rows := found.map fun row => ((⟨(BackendJson.fromLE row.coin.txid, row.coin.vout), row.coin.amount,
    row.coin.height⟩ : Supervisor.Coin), row.since)
  for line in told do check ((said.splitOn line).length > 1) s!"{label}: did not say {line}"
  check (⟨height, block⟩ == (← m.tip) && time == medianTime height && rows.map (·.1) == (← m.coins) &&
    rows.all fun (coin, since) => since == medianTime (coin.height - 1)) s!"{label}: not the vault at the tip"
  check ((← scans m) == count) s!"{label}: {← scans m} scans"

private def refuses (m : Model) (label reason : String) : IO Unit := do
  let (_, .error said) ← operate m | throw (IO.userError s!"{label}: accepted")
  check ((said.splitOn reason).length > 1) s!"{label}: {said}"
  check ((← scans m) == 1) s!"{label}: scanned again"

/-- Answers of the backend's own, except the first `count` that `pick` names. -/
private def faulty (m : Model) (pick : String → String → Bool) (count : Nat)
    (instead : Nat → IO (Option (Except Failure String))) : IO Unit := do
  let used ← IO.mkRef 0
  put m.fault fun method params => do
    let nth ← used.get
    unless pick method params && nth < count do return none
    put used (nth + 1)
    instead nth

private def operatorWalk : IO Unit := do
  let m ← start
  put m.fate fun _ _ => { lasts := 9 * hour }
  for i in [:50] do m.at ((i + 1) * 10 * minute) (arrive m i)
  accepts m "an operator scan of nine hours" (told := ["(50%)", "walked the new blocks to height 70"])
  check ((← m.count "getblock [") == 50 && !(← m.log.get).any (·.endsWith ",3]")) "the walk reads each raw block once"
  -- Another scan runs first. Its result is not ours.
  let m ← start
  put m.fate fun _ nth => if nth == 0 then { lasts := 2 * hour, drop := some minute } else {}
  accepts m "an operator scan after a lost one" 2 ["waiting for another scan on this Bitcoin Core to end (50%)"]
  let unanswered : Nat → Failure := fun nth => #[.timeout, .transport, .rpc (-28), .unavailable][nth]?.getD .timeout
  for call in ["getblock", "getrawtransaction", "getbestblockhash"] do
    let m ← start
    m.at 500 (for i in [:4] do arrive m i)
    faulty m (fun method _ => method == call) 4 fun nth => return some (.error (unanswered nth))
    accepts m s!"four unanswered {call} calls" (told := (List.range 4).map
      fun nth => s!"Bitcoin Core {call}: Bitcoin Core did not answer ({Operator.Core.explain { client := m.client } (unanswered nth)}); asking again")
    check ((← m.count "getblockchaininfo") == 2) s!"an unanswered {call} call cost a bracket"
  for (call, failure) in [("getblock", .rpc (-1)), ("getrawtransaction", .rpc (-5)), ("getblockheader", .oversized), ("getblockhash", .malformed)] do
    let m ← start
    m.at 500 (arrive m 0)
    faulty m (fun method _ => method == call) 1 fun _ => return some (.error failure)
    refuses m s!"a failed {call} call" call
  let m ← start
  let cut := { m.client with limits.quick := 60000, long := fun _ _ _ _ => throw .oversized }
  check ((← (Operator.Core.inventory { client := cut } vault).run) matches .error _) "a scan reply over the cap gave an inventory"
  -- Bad evidence in the walk: another block, a missing transaction, a block of another branch.
  let m ← start
  m.at 500 (arrive m 0)
  faulty m (fun method _ => method == "getblock") 1 fun _ =>
    return some (.ok (text (Verifier.hexEncode ((← m.chain.get)[4]!.raw))))
  refuses m "another block" "does not match its hash"
  let m ← start
  m.at 500 (arrive m 0)
  faulty m (fun method _ => method == "getblock") 1 fun _ => do
    let block := (← m.chain.get).back!
    return some (.ok (text (Verifier.hexEncode (block.raw.extract 0 80 ++ BackendJson.le 1 1 ++ (block.txs.head!).bytes))))
  refuses m "a missing transaction" "does not match its hash"
  let m ← start
  m.shorten 18
  for _ in [:3] do m.mine (tag := 1)
  let stray ← m.tip
  m.shorten 18
  for _ in [:2] do m.mine
  m.at 500 (arrive m 0)
  faulty m (fun method params => method == "getblockhash" && params == "[21]") 1 fun _ => return some (.ok (shown stray.hash))
  refuses m "a block of another branch" "does not follow"

private def operatorBracket : IO Unit := do
  -- A block lands in each of four brackets.
  let m ← start
  let armed ← IO.mkRef 0
  put m.fault fun method _ => do
    if method == "getblockchaininfo" then armed.modify (· + 1)
    if method == "getrawtransaction" && 2 ≤ (← armed.get) && (← m.tip).height < 19 + (← armed.get) && (← armed.get) ≤ 5 then arrive m (← armed.get)
    return none
  accepts m "a block in each of four brackets" (told := [21, 22, 23].map fun height =>
    s!"the tip moved during the check at height {height}; that check is discarded")
  check ((← armed.get) == 6 && (← m.tip).height == 24) s!"brackets: {← armed.get}"
  -- The backend reports a move three times and shows no other tip.
  let m ← start
  put m.fault fun method _ => do
    let last := (← m.log.get).toList.reverse.drop 1 |>.head?.getD ""
    return if method == "getbestblockhash" && last.startsWith "getblockheader" then some (.ok (shown 5)) else none
  refuses m "a move without a new tip" "moved tip 3 times"
  check ((← m.count "getblockchaininfo") == 4) "more than three brackets at one tip"
  -- The scan's own block, a walked block and the end of the chain leave it.
  let m ← start
  m.at 500 do
    m.shorten 19
    m.mine (tag := 1)
  accepts m "a replaced scan block" 2 ["block 20 left the active chain; its inventory is discarded"]
  for short in [false, true] do
    let m ← start
    m.at 500 (arrive m 0)
    let opened ← IO.mkRef 0
    put m.fault fun method _ => do
      if method == "getblockchaininfo" then opened.modify (· + 1)
      if method == "getblockchaininfo" && (← opened.get) == 2 then
        if short then m.shorten 18 else
          m.shorten 20
          m.mine (tag := 1)
      return none
    accepts m "a replaced walked block" 2 ["block 21 left the active chain; its inventory is discarded"]

/-- A header that is another block's, at another height or off the active chain refuses as evidence. -/
private def operatorHeaders : IO Unit := do
  for (label, pick) in [("a header with another hash", 0), ("a header at another height", 1), ("a header off the active chain", 2)] do
    let m ← start
    let (tip, depth) := (← m.tip, fun (n : Int) => s!"\"confirmations\":{n},")
    faulty m (fun method _ => method == "getblockheader") 1 fun _ => return some (.ok (s!"\{\"hash\":" ++
      shown (if pick == 0 then tip.hash + 1 else tip.hash) ++ s!",\"height\":{if pick == 1 then 19 else 20}," ++
      depth (if pick == 2 then -1 else 1) ++ s!"\"time\":1,\"mediantime\":{medianTime 20},\"previousblockhash\":{shown 1}}"))
    refuses m label "chain evidence: a header is not the active block's"

/-- `OPR-84`: a budget of what one bracket takes, and no more, is enough however many large blocks are walked
    before it and after a bracket that a new block discarded. One less of anything refuses. -/
private def operatorBudget : IO Unit := do
  let large : Tx := { inputs := [purse], outputs := List.replicate 200 (1, ⟨Array.replicate 250 0x6a⟩), tag := 300 }
  let read := fun (moved : Bool) (budget : Operator.Budget) => do
    let m ← start
    let opened ← IO.mkRef 0
    if moved then
      put m.fault fun method _ => do
        if method == "getblockchaininfo" then opened.modify (· + 1)
        if method == "getrawtransaction" && (← opened.get) == 2 && (← m.tip).height == 20 then m.mine [large]
        return none
    else
      put m.fate fun _ _ => { lasts := hour }
      for i in [:10] do m.at ((i + 1) * minute) (m.mine [large])
    let (core, meter) ← ({ client := m.client } : Operator.Core).metered budget
    let (_, result) ← IO.FS.withIsolatedStreams (core.accept vault { prove := fun _ _ _ => return some () }).run
    return (result.map (·.1.height), ← meter.spent.get)
  let (_, need) ← read false {}
  check (0 < need.calls && need.decoded < 100000) "the read of a budget took nothing, or a block"
  let exact : Operator.Budget := { calls := need.calls, raw := need.raw, decoded := need.decoded }
  for (moved, height, what) in [(false, 30, "ten large blocks"), (true, 21, "a bracket after a discarded one")] do
    let (result, _) ← read moved exact
    check (result.toOption == some height) s!"the budget of one bracket did not hold {what}: {repr result}"
    for (short, what) in [({ exact with calls := need.calls - 1 }, "backend calls"), ({ exact with raw := need.raw - 1 }, "bytes of raw replies"),
        ({ exact with decoded := need.decoded - 1 }, "bytes of decoded data")] do
      let (.error said, _) ← read moved short | throw (IO.userError s!"a bracket over its {what} was accepted")
      check (said.startsWith "composition budget exhausted: " && said.endsWith what) s!"a bracket over its {what}: {said}"

def run : IO UInt32 := do
  for (name, action) in [("long scan", longScan), ("lost replies", lostReplies), ("stalls", stalls),
      ("odd replies", oddReplies), ("undone", undone), ("reorgs", reorgs), ("stale cache", staleCache), ("wallet", walletImport), ("import tip", importTip),
      ("states", states), ("operator walk", operatorWalk), ("operator bracket", operatorBracket),
      ("operator headers", operatorHeaders), ("operator budget", operatorBudget)] do
    let begun ← IO.monoMsNow
    orExit action
    IO.println s!"{name}: {(← IO.monoMsNow) - begun} ms"
  IO.println "long chain cases passed"
  return 0

end Tests.NodeTest.Chain
