import Node.S25.VaultCache

/-! A scripted Bitcoin Core on a clock of its own, so that hours pass in milliseconds. Blocks have
    real headers and transactions. One long operation runs at a time and ends when the clock gets
    there: `Client.wait` moves the clock, and it runs the events that fall due on the way. -/

namespace Tests.NodeTest.Core

open Node Node.Http Node.Rpc Node.BackendJson
open Lean (Json)

def check (b : Bool) (label : String) : IO Unit := do
  unless b do throw (IO.userError label)

/-- A write that several threads may race: the runtime loses a plain `set` that meets a `get`. -/
def put (cell : IO.Ref α) (value : α) : BaseIO Unit := cell.modify fun _ => value

def vault : ByteArray := ⟨#[0, 32] ++ Array.replicate 32 1⟩
def other : ByteArray := ⟨#[0x51]⟩

/-- No inputs is a coinbase. -/
structure Tx where
  inputs : List Backend.Point := []
  outputs : List (Nat × ByteArray)
  tag : Nat := 0
  deriving Inhabited

def Tx.bytes (tx : Tx) : ByteArray := Id.run do
  let inputs := if tx.inputs.isEmpty then [(0, 0xffffffff)] else tx.inputs
  let mut out := le 4 1 ++ le 1 inputs.length
  for (id, index) in inputs do out := out ++ le 32 id ++ le 4 index ++ le 1 0 ++ le 4 0xffffffff
  out := out ++ le 1 tx.outputs.length
  for (amount, script) in tx.outputs do out := out ++ le 8 amount ++ le 1 script.size ++ script
  return out ++ le 4 tx.tag

def Tx.id (tx : Tx) : Nat := fromLE (Verifier.doubleSha256 tx.bytes)

structure Mined where
  anchor : Backend.Anchor
  parent : Nat
  txs : List Tx
  raw : ByteArray
  deriving Inhabited

def blockTime (height : Nat) : Nat := 1000000 + 600 * height

/-- Core's median of the last eleven block times. -/
def medianTime (height : Nat) : Nat :=
  let span := min 11 (height + 1)
  blockTime (height + 1 - span + span / 2)

/-- How one long operation goes. Times are milliseconds from its start. -/
structure Fate where
  lasts : Nat := 1000
  /-- Its connection is lost then, and the backend goes on without it. -/
  drop : Option Nat := none
  /-- The backend ends it without a reply, and the connection stays open. -/
  silent : Bool := false
  /-- Its position does not move between these. -/
  frozen : Nat × Nat := (0, 0)
  /-- It names one block too few. -/
  short : Bool := false

structure Op where
  method : String
  fate : Fate
  start : Nat
  reply : IO.Promise (Except Failure String)
  closed : IO.Promise Unit
  /-- What the backend does and answers when it is done. -/
  finish : IO String

structure Wallet where
  made : Bool := false
  loaded : Bool := false
  descriptors : List (String × Nat) := []
  label : String := ""
  /-- The blocks whose effects it holds. -/
  covered : Std.HashSet Nat := {}
  /-- Those that connected with a spend of a vault coin it did not hold yet. Only a rescan shows it the spend. -/
  blind : Std.HashSet Nat := {}
  /-- Coins that an unconfirmed transaction it knows spends. It lists none of them, not even after
      that transaction has left the mempool. -/
  spending : List Backend.Point := []
  locked : List Backend.Point := []

structure Model where
  chain : IO.Ref (Array Mined)
  known : IO.Ref (Std.HashMap Nat Mined)
  outs : IO.Ref (Std.HashMap Backend.Point (Nat × ByteArray × Nat))
  clock : IO.Ref Nat
  events : IO.Ref (List (Nat × IO Unit))
  held : IO.Ref Bool
  op : IO.Ref (Option Op)
  /-- From the method and how many of its kind went before. -/
  fate : IO.Ref (String → Nat → Fate)
  /-- An answer in place of the backend's own. -/
  fault : IO.Ref (String → String → IO (Option (Except Failure String)))
  log : IO.Ref (Array String)
  wallet : IO.Ref Wallet

def text (value : String) : String := (Json.str value).compress
def shown (id : Nat) : String := text (display id)
def coinText (amount : Nat) : String :=
  let rest := toString (amount % 100000000)
  s!"{amount / 100000000}.{"".pushn '0' (8 - rest.length)}{rest}"

def Model.tip (m : Model) : IO Backend.Anchor := do
  let some last := (← m.chain.get).back? | throw (IO.userError "empty chain")
  return last.anchor

/-- When each long operation of this kind began. -/
def Model.starts (m : Model) (method : String) : IO (List Nat) :=
  return (← m.log.get).toList.filterMap fun line =>
    if line.startsWith s!"{method} started " then (line.drop (method.length + 9)).toNat? else none

/-- Adds a block on the active chain. `tag` tells the branches of a fork apart. -/
def Model.mine (m : Model) (txs : List Tx := []) (reward := other) (tag := 0) : IO Unit := do
  let chain ← m.chain.get
  let height := chain.size
  let parent := (chain.back?.map (·.anchor.hash)).getD 0
  let txs := { outputs := [(5000000000, reward)], tag := height * 16 + tag : Tx } :: txs
  let root ← IO.ofExcept ((Backend.merkle (txs.map (·.id))).mapError fun e => IO.userError s!"{repr e}")
  let header := le 4 1 ++ le 32 parent ++ le 32 root ++ le 4 (blockTime height) ++ le 4 0x207fffff ++ le 4 0
  let anchor : Backend.Anchor := ⟨height, fromLE (Verifier.doubleSha256 header)⟩
  let block : Mined := ⟨anchor, parent, txs, txs.foldl (· ++ ·.bytes) (header ++ le 1 txs.length)⟩
  put m.chain (chain.push block)
  m.known.modify (·.insert anchor.hash block)
  for tx in txs do
    let id := tx.id
    for ((amount, script), index) in tx.outputs.zipIdx do
      m.outs.modify (·.insert (id, index) (amount, script, height))
  let (blocks, outs) := (← m.chain.get, ← m.outs.get)
  m.wallet.modify fun wallet => if wallet.loaded && !wallet.descriptors.isEmpty then
    let covered := wallet.covered.insert anchor.hash
    let unknown := (txs.flatMap (·.inputs)).any fun point => outs[point]?.any fun (_, script, height) =>
      script == vault && !blocks[height]?.any (covered.contains ·.anchor.hash)
    { wallet with covered, blind := if unknown then wallet.blind.insert anchor.hash else wallet.blind } else wallet

/-- Disconnects the blocks above a height. -/
def Model.shorten (m : Model) (height : Nat) : IO Unit := m.chain.modify (·.take (height + 1))

def Model.create (blocks : Nat) (each : Nat → List Tx := fun _ => []) : IO Model := do
  let m : Model := ⟨← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef 0, ← IO.mkRef [], ← IO.mkRef false,
    ← IO.mkRef none, ← IO.mkRef fun _ _ => {}, ← IO.mkRef fun _ _ => pure none, ← IO.mkRef #[], ← IO.mkRef {}⟩
  for height in [:blocks + 1] do m.mine (each height)
  return m

/-- The vault's coins from the blocks themselves, in outpoint order. -/
def Model.coins (m : Model) (covered : Nat → Bool := fun _ => true) (blind : Nat → Bool := fun _ => false) : IO (List Supervisor.Coin) := do
  let mut coins : List Supervisor.Coin := []
  for block in ← m.chain.get do
    if covered block.anchor.hash then
      for tx in block.txs do
        let id := tx.id
        coins := coins.filter fun coin => blind block.anchor.hash || !tx.inputs.contains coin.point
        for ((amount, script), index) in tx.outputs.zipIdx do
          if script == vault then coins := ⟨(id, index), amount, block.anchor.height⟩ :: coins
  return sorted coins
where sorted (coins : List Supervisor.Coin) := coins.mergeSort fun a b =>
  a.point.1 < b.point.1 || (a.point.1 == b.point.1 && a.point.2 ≤ b.point.2)

/-- Runs a case or an event. A failed one ends the process: it may run in a job that swallows the
    error, or leave a job that never ends. -/
def orExit (action : IO Unit) : IO Unit := do
  try action catch error =>
    IO.eprintln s!"node-test: {error}"
    IO.Process.forceExit 1

def Model.at (m : Model) (after : Nat) (event : IO Unit) : IO Unit := do
  let time := (← m.clock.get) + after
  let action := orExit event
  m.events.modify fun events => events.filter (·.1 ≤ time) ++ [(time, action)] ++ events.filter (time < ·.1)

def Model.count (m : Model) (call : String) : IO Nat := return ((← m.log.get).filter (·.startsWith call)).size

private def Op.position (op : Op) (now : Nat) : Nat :=
  let passed := now - op.start
  let passed := if op.fate.frozen.1 ≤ passed && passed < op.fate.frozen.2 then op.fate.frozen.1 else passed
  min 99 (passed * 100 / max 1 op.fate.lasts)

private def Model.busy (m : Model) (wallet : Bool) : IO (Option Op) := do
  let some op ← m.op.get | return none
  return if op.start + op.fate.lasts ≤ (← m.clock.get) || (op.method != "scantxoutset") != wallet then none else some op

private def active (chain : Array Mined) (block : Mined) : Bool :=
  chain[block.anchor.height]?.any (·.anchor == block.anchor)

def fullBlock (m : Model) (block : Mined) : IO String := do
  let outs ← m.outs.get
  let input := fun (point : Backend.Point) =>
    let (amount, script, height) := outs.getD point (0, .empty, 0)
    s!"\{\"txid\":{shown point.1},\"vout\":{point.2},\"prevout\":\{\"height\":{height},\"value\":{coinText amount}," ++
      s!"\"scriptPubKey\":\{\"hex\":\"{Verifier.hexEncode script}\"}}}"
  let row := fun (tx : Tx) =>
    let inputs := if tx.inputs.isEmpty then "{}" else ",".intercalate (tx.inputs.map input)
    s!"\{\"txid\":{shown tx.id},\"hex\":\"{Verifier.hexEncode tx.bytes}\",\"vin\":[{inputs}]}"
  let (height, id) := (block.anchor.height, block.anchor.hash)
  return s!"\{\"height\":{height},\"hash\":{shown id},\"previousblockhash\":{shown block.parent}," ++
    s!"\"merkleroot\":{shown (fromLE (block.raw.extract 36 68))},\"versionHex\":\"00000001\",\"bits\":\"207fffff\"," ++
    s!"\"time\":{blockTime height},\"nonce\":0,\"tx\":[{",".intercalate (block.txs.map row)}]}"

/-- One quick call. An error is Core's code. -/
private def Model.answer (m : Model) (method : String) (args : Array Json) : IO (Except Int String) := do
  let chain ← m.chain.get
  let tip ← m.tip
  let wallet ← m.wallet.get
  let arg := fun (index : Nat) => (args[index]?.getD .null)
  let name := fun (index : Nat) => ((arg index).getStr?.toOption.bind fun s => (hash (.string s)).toOption).getD 0
  match method with
  | "getblockchaininfo" =>
    return .ok s!"\{\"blocks\":{tip.height},\"bestblockhash\":{shown tip.hash},\"initialblockdownload\":false}"
  | "getbestblockhash" => return .ok (shown tip.hash)
  | "getblockhash" =>
    let some block := ((arg 0).getNat?.toOption.bind (chain[·]?)) | return .error (-8)
    return .ok (shown block.anchor.hash)
  | "getblockheader" =>
    let some block := (← m.known.get)[name 0]? | return .error (-5)
    let height := block.anchor.height
    let depth : Int := if active chain block then tip.height + 1 - height else -1
    return .ok (s!"\{\"hash\":{shown block.anchor.hash},\"height\":{height},\"confirmations\":{depth}," ++
      s!"\"time\":{blockTime height},\"mediantime\":{medianTime height}," ++
      s!"\"previousblockhash\":{shown block.parent}}")
  | "getblock" =>
    let some block := (← m.known.get)[name 0]? | return .error (-5)
    if arg 1 == Lean.toJson 0 then return .ok (text (Verifier.hexEncode block.raw))
    return .ok (← fullBlock m block)
  | "getrawtransaction" =>
    let some block := (← m.known.get)[name 2]? | return .error (-5)
    let some tx := block.txs.find? (·.id == name 0) | return .error (-5)
    return .ok (text (Verifier.hexEncode tx.bytes))
  | "scantxoutset" =>
    let some op ← m.busy false | return .ok "null"
    return .ok s!"\{\"progress\":{op.position (← m.clock.get)}}"
  | "createwallet" =>
    if wallet.made then return .error (-4)
    put m.wallet { made := true, loaded := true }
    return .ok s!"\{\"name\":{(arg 0).compress}}"
  | "getdescriptorinfo" => return .ok "{\"checksum\":\"checksum\"}"
  | "deriveaddresses" => return .ok "[\"address\"]"
  | _ =>
    unless wallet.loaded do return .error (-18)
    match method with
    | "getwalletinfo" =>
      let scanning ← match ← m.busy true with
        | some op => pure s!"\{\"duration\":1,\"progress\":0.{("".pushn '0' (2 - (toString (op.position (← m.clock.get))).length)) ++
            toString (op.position (← m.clock.get))}}"
        | none => pure "false"
      return .ok s!"\{\"private_keys_enabled\":false,\"descriptors\":true,\"scanning\":{scanning}}"
    | "listdescriptors" =>
      let rows := wallet.descriptors.map fun (desc, time) => s!"\{\"desc\":{text desc},\"timestamp\":{time}}"
      return .ok s!"\{\"descriptors\":[{",".intercalate rows}]}"
    | "getaddressinfo" =>
      return .ok s!"\{\"labels\":[{if wallet.label == "" then "" else text wallet.label}]}"
    | "setlabel" =>
      put m.wallet { wallet with label := (arg 1).getStr?.toOption.getD "" }
      return .ok "null"
    | "listunspent" =>
      let known := (← m.coins wallet.covered.contains wallet.blind.contains).filter fun coin =>
        !(wallet.spending ++ wallet.locked).contains coin.point
      let rows := known.map fun coin =>
        s!"\{\"txid\":{shown coin.point.1},\"vout\":{coin.point.2},\"amount\":{coinText coin.amount}," ++
          s!"\"scriptPubKey\":\"{Verifier.hexEncode vault}\",\"confirmations\":{tip.height + 1 - coin.height}}"
      return .ok s!"[{",".intercalate rows}]"
    | "listlockunspent" =>
      return .ok s!"[{",".intercalate (wallet.locked.map fun (id, index) => s!"\{\"txid\":{shown id},\"vout\":{index}}")}]"
    | "listsinceblock" =>
      let rows := wallet.spending.map fun _ => "{\"category\":\"send\",\"confirmations\":0}"
      return .ok s!"\{\"transactions\":[{",".intercalate rows}],\"lastblock\":{shown tip.hash}}"
    | _ => throw (IO.userError s!"the scripted backend has no {method}")

private def calls (body : ByteArray) : IO (List (String × Array Json)) := do
  let rows ← IO.ofExcept (((Json.parse (String.fromUTF8! body)).bind (·.getArr?)).mapError IO.userError)
  rows.toList.mapM fun row => IO.ofExcept <| Except.mapError IO.userError do
    return (← (← row.getObjVal? "method").getStr?, ← (← row.getObjVal? "params").getArr?)

private def framed (rows : List (Except Int String)) : ByteArray :=
  let row := fun ((answer, id) : Except Int String × Nat) => s!"\{\"jsonrpc\":\"2.0\",\"id\":{id}," ++ match answer with
    | .ok result => s!"\"result\":{result}}"
    | .error code => s!"\"error\":\{\"code\":{code}}}"
  s!"[{",".intercalate (rows.zipIdx.map row)}]".toUTF8

private def Model.post (m : Model) (body : ByteArray) (millis : Nat) : Call ByteArray := do
  let mut rows := []
  for (method, args) in ← calls body do
    let params := (Json.arr args).compress
    m.log.modify (·.push s!"{method} {params}")
    match ← (← m.fault.get) method params with
    | some (.ok reply) => rows := .ok reply :: rows
    | some (.error (.rpc code)) => rows := .error code :: rows
    | some (.error failure) =>
      if failure == .timeout then m.clock.modify (· + millis)
      throw failure
    | none => rows := (← m.answer method args) :: rows
  return framed rows.reverse

private def Model.long (m : Model) (body : ByteArray) (closed : IO.Promise Unit) : Call ByteArray := do
  let [(method, args)] ← calls body | throw .malformed
  let nth ← m.count s!"{method} started"
  let fate := (← m.fate.get) method nth
  let wallet := method != "scantxoutset"
  m.log.modify (·.push s!"{method} {(Json.arr args).compress}")
  if (← m.busy wallet).isSome then return framed [.error (if wallet then -4 else -8)]
  let number := fun (index : Nat) => ((args[index]?.getD .null).getNat?.toOption).getD 0
  let finish : IO String ← match method with
    | "scantxoutset" =>
      let tip ← m.tip
      let rows := (← m.coins).map fun coin => s!"\{\"txid\":{shown coin.point.1},\"vout\":{coin.point.2}," ++
        s!"\"scriptPubKey\":\"{Verifier.hexEncode vault}\",\"amount\":{coinText coin.amount},\"height\":{coin.height}}"
      pure (pure (s!"\{\"success\":true,\"height\":{tip.height},\"bestblock\":{shown tip.hash}," ++
        s!"\"unspents\":[{",".intercalate rows}]}"))
    | "loadwallet" =>
      if (← m.wallet.get).loaded then return framed [.error (-35)]
      pure do
        m.wallet.modify ({ · with loaded := true })
        return "{\"name\":\"wallet\"}"
    | "importdescriptors" => pure do
      let row := (args[0]?.bind fun rows => (rows.getArrVal? 0).toOption).getD .null
      let part := fun name => ((row.getObjVal? name).bind (·.getStr?)).toOption.getD ""
      let desc := part "desc"
      let height := (← m.tip).height
      m.wallet.modify fun wallet => { wallet with
        descriptors := wallet.descriptors.filter (·.1 != desc) ++ [(desc, blockTime (height - min height 5))]
        label := if desc.startsWith "raw(6a" then wallet.label else part "label" }
      return "[{\"success\":true}]"
    | _ => pure do
      let (first, last) := (number 0, number 1 - if fate.short then 1 else 0)
      for block in (← m.chain.get).extract first (last + 1) do
        m.wallet.modify fun wallet => { wallet with
          covered := wallet.covered.insert block.anchor.hash, blind := wallet.blind.erase block.anchor.hash }
      return s!"\{\"start_height\":{first},\"stop_height\":{last}}"
  m.log.modify (·.push s!"{method} started {← m.clock.get}")
  let reply ← IO.Promise.new
  put m.op (some ⟨method, fate, ← m.clock.get, reply, closed, finish⟩)
  let ended := closed.result?.map (fun _ => some (Except.error Failure.cancelled)) (sync := true)
  match ← IO.waitAny [reply.result?, ended] with
  | some (.ok text) => return framed [.ok text]
  | some (.error failure) => throw failure
  | none => throw .transport

/-- Runs the clock forward, with everything that falls due, until a task ends or the time is up. -/
private partial def Model.wait (m : Model) (tasks : List (Task Unit)) (millis : Nat) : IO Unit := do
  while ← m.held.get do IO.sleep 1
  let ended : IO Bool := tasks.anyM fun task => IO.hasFinished task
  let sent : IO Bool := do
    let some op ← m.op.get | return false
    return !(← op.closed.isResolved) && !(← op.reply.isResolved)
  -- The operation that this wait is for reaches the backend first.
  unless tasks.isEmpty do
    while !(← ended) && !(← sent) do IO.sleep 0
  let target := (← m.clock.get) + millis
  repeat
    if ← ended then return
    let now ← m.clock.get
    let event := (← m.events.get).head?.map (·.1)
    let due : Option Nat ← do
      let some op ← m.op.get | pure none
      let stop := op.start + op.fate.lasts
      pure (if ← op.reply.isResolved then some (max now stop) else
        match op.fate.drop with
        | some drop => some (op.start + drop)
        | none => if op.fate.silent && stop ≤ now then none else some stop)
    let next := [event, due].filterMap id |>.foldl (fun least time => some (least.elim time (min time))) none
    let some next := next.filter (· ≤ target)
      | put m.clock (max now target)
        return
    put m.clock (max now next)
    if event == some next then
      let some (_, action) := (← m.events.get).head? | return
      m.events.modify (·.drop 1)
      action
    else if let some op ← m.op.get then
      if op.fate.drop.any (op.start + · == next) && !(← op.reply.isResolved) then
        op.reply.resolve (.error .transport)
      else
        let done ← op.finish
        if ← op.reply.isResolved then put m.op none
        else unless op.fate.silent do
          op.reply.resolve (.ok done)
      if (← op.reply.isResolved) && !tasks.isEmpty && !(← op.closed.isResolved) then
        discard <| IO.waitAny (tasks.head! :: tasks.tail) (by simp)
        return

def Model.client (m : Model) : Client where
  post _ body _ millis _ := m.post body millis
  now := m.clock.get
  long _ body _ closed := m.long body closed
  wait := m.wait

/-- Runs one step while the clock of a job it starts stands still. -/
def Model.hold (m : Model) (step : IO α) : IO α := do
  put m.held true
  try step finally put m.held false

end Tests.NodeTest.Core
