import Operator.Vault
import Node.Supervisor
import Std.Internal.UV.Signal

/-! `OPR-50` and `OPR-82`: the vault's coins from the operator's own Bitcoin Core.

    One full scan runs inside the command for as long as it takes. A complete scan is kept while
    its block is on the active chain: the blocks that arrived since are walked into it one at a
    time. At the tip, one bracket of quick reads proves each coin from its own block. New blocks
    cost another walk and another bracket, never another scan. -/

namespace Operator

open Verifier
open Node (Backend.Anchor Backend.blockHash)
open Node.BackendJson (J field array str nat hash hex bool int display)
open Node.Supervisor (Inventory Phase Pace unanswered pause)

/-- One vault coin proved from the block that made it. -/
structure Row where
  coin : Psbt.Coin
  /-- The median time past of the block before it, which its lock counts from. -/
  since : Nat
  /-- The median time past of its own block, which its age counts from (`OPR-65`). -/
  time : Nat
  coinbase : Bool
  /-- The block that made it, and the bytes of its creating transaction. -/
  block : Nat
  size : Nat

/-- `OPR-33`: a coinbase output with fewer than 100 confirmations at the tip. -/
def Row.immature (row : Row) (tip : Nat) : Bool := row.coinbase && tip < row.coin.height + 99

/-- Every confirmed vault coin at one tip, each proved by its own chain evidence. -/
structure Accepted where
  height : Nat
  /-- The tip's median time past. -/
  time : Nat
  rows : List Row

/-- At most this many brackets open at one tip. -/
def bracketLimit : Nat := 3

/-- What a command asks of a bracket beyond `OPR-82`'s evidence. `recover` asks nothing, and a composer
    reads every coin with the mempool included (`OPR-33`). No refusal names a coin (`OPR-8`). -/
structure Reading (α : Type) where
  /-- The refusal of evidence that arrived and does not hold, from what is wrong with it. -/
  fault : String → String := fun what => s!"chain evidence: {what}"
  /-- The refusal when every bracket of one tip was discarded. -/
  moved : Nat → String := fun height =>
    s!"chain evidence: Bitcoin Core reported a moved tip {bracketLimit} times at block {height}"
  /-- The refusal of a coin that is gone when the bracket closes. None reads no coin with the mempool. -/
  absent : Option String := none
  /-- Runs when a bracket opens over so many coins, before any of them is read. -/
  start : Nat → Run Unit := fun _ => pure ()
  /-- What is kept of a coin's creating transaction, with the tip and no rows yet. -/
  keep : Accepted → Row → ByteArray → Run ByteArray := fun _ _ _ => pure .empty
  /-- Judges the coins that opened with no unspent output, after the evidence. `none` is a moved tip. -/
  prove : Node.Backend.Anchor → List Row → List Row → Run (Option α)

/-- Progress goes to the error stream. The result alone goes to standard output. -/
private def say (text : String) : IO Unit := discard (IO.eprintln text).toBaseIO

/-- Runs a read of the vault's coins. An interrupt during it ends the program with status 1. -/
private def interruptible (scanning : IO.Ref Bool) (work : Run α) : Run α := do
  let signal ← attempt (Std.Internal.UV.Signal.mk 2 false) "cannot watch for an interrupt"
  let caught ← attempt signal.next "cannot watch for an interrupt"
  let seen := caught.result?
  let _ ← IO.asTask (prio := .dedicated) do
    if (← IO.wait seen).isSome then
      say "interrupted: nothing was composed, sent or deleted"
      if ← scanning.get then
        say ("Bitcoin Core may still be finishing the scan. Its result is lost, and a later run waits " ++
          "for it to end before it starts its own")
      IO.Process.forceExit 1
  try work finally discard signal.stop.toBaseIO

/-- One read that an unanswered call does not end: it proves nothing, so the same call is repeated.
    `over` is the refusal of a reply above a limit of the caller's own. -/
private def persist (core : Core) (what : String) (over : Option String) (call : Node.Http.Call α) : Run α := do
  let pace ← IO.mkRef ({} : Pace)
  repeat
    match ← call.run with
    | .ok value => return value
    | .error failure =>
      if let (.oversized, some over) := (failure, over) then throw over
      unless unanswered failure do throw s!"{what} failed: {core.explain failure}"
      say s!"{what}: Bitcoin Core did not answer ({core.explain failure}); asking again"
      pause core.client pace
  throw "unreachable"

/-- One read, repeated until it is answered. It is charged once to the meter, before it is made: its
    reply may take no more than what is left. `hex` is a reply that decodes to half its size. -/
def Core.ask (core : Core) (method params : String) (decode : Node.Http.Call J → Node.Http.Call α) (hex := false) :
    Run α := do
  let call := fun limit => decode (Node.Rpc.call core.client method params "" limit)
  let what := s!"Bitcoin Core {method}"
  let some meter := core.meter | persist core what none (call replyLimit)
  let (limit, over) ← meter.open hex replyLimit
  let value ← persist core what over (call limit)
  meter.close hex
  return value

def Core.get (core : Core) (method params : String) (decode : J → Node.BackendJson.Read α) (hex := false) : Run α :=
  core.ask method params (fun reply => do liftExcept (decode (← reply))) hex

private def Core.best (core : Core) : Run Nat := core.get "getbestblockhash" "" hash

private def Core.at (core : Core) (height : Nat) : Run (Option Nat) :=
  core.ask "getblockhash" (toString height) fun reply => Node.Rpc.optional (-8) do liftExcept (hash (← reply))

private def Core.holds (core : Core) (anchor : Backend.Anchor) : Run Bool :=
  return (← core.at anchor.height) == some anchor.hash

/-- The block's effect: a coin leaves by its outpoint and joins by its script, in block order. -/
def applyBlock (script : ByteArray) (height : Nat) (coins : List Node.Supervisor.Coin)
    (txs : List (Nat × Transaction)) : List Node.Supervisor.Coin := Id.run do
  let mut held : Std.HashMap Node.Backend.Point Node.Supervisor.Coin := .ofList (coins.map fun coin => (coin.point, coin))
  for (id, tx) in txs do
    for input in tx.inputs do held := held.erase (Node.Backend.point input)
    for (output, index) in tx.outputs.toList.zipIdx do
      if output.script == script then held := held.insert (id, index) ⟨(id, index), output.amount, height⟩
  return held.values

/-- Brings the inventory to the tip, one block in memory at a time. `none` is proof that its block left the
    active chain. No total is charged, since that would refuse a vault because blocks arrived (`OPR-84`). -/
private def Core.walk (core : Core) (script : ByteArray) (start : Inventory) : Run (Option Inventory) := do
  let mut inventory := start
  let pace ← IO.mkRef ({} : Pace)
  repeat
    let anchor := inventory.anchor
    if (← core.best) == anchor.hash then
      if start.anchor != anchor then say s!"walked the new blocks to height {anchor.height}"
      return some inventory
    let height := anchor.height + 1
    let some id ← core.at height
      | unless ← core.holds anchor do return none
        say s!"no block at height {height} yet; reading the tip again"
        pause core.client pace
        continue
    let bytes ← core.get "getblock" s!"\"{display id}\",0" hex
    let (parent, txs) ← read (Node.Backend.readRawBlock id bytes) s!"block {height} does not match its hash or merkle root"
    unless parent == anchor.hash do
      unless ← core.holds anchor do return none
      throw s!"block {height} does not follow block {anchor.height}, which is still active"
    inventory := ⟨⟨height, id⟩, applyBlock script height inventory.coins txs⟩
    pace.set {}
    if (height - start.anchor.height) % 144 == 0 then say s!"walking the new blocks: height {height}"
  throw "unreachable"

/-- A header on the active chain: its median time past and its parent. One of another block, at another
    height or off the active chain is evidence that does not hold, not a reply outside its shape. -/
private def Core.header (core : Core) (fault : String → String) (id height : Nat) : Run (Nat × Option Nat) := do
  let (holds, header) ← core.get "getblockheader" s!"\"{display id}\"" fun row => do
    let holds := (← field row "hash" >>= hash) == id && (← field row "height" >>= nat) == height &&
      0 < (← field row "confirmations" >>= int)
    return (holds, ← field row "mediantime" >>= nat, ← (Node.BackendJson.field? row "previousblockhash").mapM hash)
  unless holds do throw (fault "a header is not the active block's at its height")
  return header

/-- One coin proved from the block that made it, never from a mempool-inclusive read. -/
private def Core.evidence (core : Core) (script : ByteArray) (reading : Reading α) (tip : Accepted)
    (coin : Node.Supervisor.Coin) : Run Row := do
  let some id ← core.at coin.height | throw (reading.fault "no active block at a coin's height")
  let raw ← core.get "getrawtransaction" s!"\"{display coin.point.1}\",false,\"{display id}\"" (hex := true) fun row => do
    Node.Backend.parseRaw (← hex row) (keepStacks := false)
  unless raw.id == coin.point.1 && raw.tx.outputs[coin.point.2]? == some ⟨coin.amount, script⟩ do
    throw (reading.fault "a coin's transaction does not make its output")
  let (time, parent) ← core.header reading.fault id coin.height
  let since ← if coin.height == 0 then pure time else do
    let some before ← core.at (coin.height - 1) | throw (reading.fault "no active block below a coin's height")
    unless parent == some before do throw (reading.fault "the block below a coin's height is not its block's parent")
    let (time, _) ← core.header reading.fault before (coin.height - 1)
    pure time
  let row := { coin := ⟨Node.BackendJson.le 32 coin.point.1, coin.point.2, coin.amount, coin.height, .empty⟩, since, time
               coinbase := raw.tx.inputs.toList.map Node.Backend.point == [(0, 0xffffffff)]
               block := id, size := raw.bytes.size : Row }
  return { row with coin.parent := ← reading.keep tip row raw.bytes }

/-- An output as `gettxout` sees it with the mempool included. A reply from another tip is a moved tip. -/
inductive Seen where
  | moved
  | absent
  | live (output : TxOutput) (depth : Nat)

def Core.seen (core : Core) (tip : Backend.Anchor) (point : Node.Backend.Point) : Run Seen :=
  core.get "gettxout" s!"{Node.Backend.pointParams point},true" fun row => do
    if row matches .null then return .absent
    unless (← field row "bestblock" >>= hash) == tip.hash do return .moved
    return .live (← Node.Backend.output row) (← field row "confirmations" >>= nat)

/-- One bracket at the inventory's block. `none` is an observed move of the tip, which discards
    every read of the bracket. Any other failure refuses the whole inventory. Each bracket has the whole
    budget of `OPR-84`, whatever one before it took. -/
private def Core.bracket (core : Core) (script : ByteArray) (reading : Reading α) (inventory : Inventory) :
    Run (Option (Accepted × α)) := do
  let anchor := inventory.anchor
  if let some meter := core.meter then meter.spent.set {}
  reading.start inventory.coins.length
  let (tip, downloading) ← core.get "getblockchaininfo" "" fun info => do
    let tip : Backend.Anchor := ⟨← field info "blocks" >>= nat, ← field info "bestblockhash" >>= hash⟩
    return (tip, ← field info "initialblockdownload" >>= bool)
  if downloading then throw "Bitcoin Core is still in its initial block download"
  unless tip == anchor && (← core.best) == anchor.hash do return none
  let (time, _) ← core.header reading.fault anchor.hash anchor.height
  let accepted : Accepted := ⟨anchor.height, time, []⟩
  -- A coin that is there has the scan's value and script, which its own transaction proves below.
  let there := fun (coin : Node.Supervisor.Coin) (output : TxOutput) (depth : Nat) => do
    unless 0 < depth && output == ⟨coin.amount, script⟩ do throw (reading.fault "a coin's output differs from the scan's")
  let mut opened := []
  for coin in inventory.coins do
    if reading.absent.isNone then break
    match ← core.seen anchor coin.point with
    | .moved => return none
    | .absent => opened := (coin, false) :: opened
    | .live output depth =>
      there coin output depth
      opened := (coin, true) :: opened
  let rows ← inventory.coins.mapM (core.evidence script reading accepted)
  let gone := (rows.zip opened.reverse).filterMap fun (row, _, live) => if live then none else some row
  let some more ← reading.prove anchor rows gone | return none
  if let some absent := reading.absent then
    for (coin, live) in opened.reverse do
      if live then
        match ← core.seen anchor coin.point with
        | .moved => return none
        | .absent => throw absent
        | .live output depth => there coin output depth
  unless (← core.best) == anchor.hash do return none
  return some ({ accepted with rows }, more)

/-- What the operator sees of the scan. A line repeats only when it changes. -/
private def progress (last : IO.Ref String) (phase : Phase) : IO Unit := do
  let part := fun (percent : Option Nat) => (percent.map fun percent => s!" ({percent}%)").getD ""
  let line := match phase with
    | .running percent => s!"scanning the UTXO set for the vault's coins{part percent}"
    | .busy percent => s!"waiting for another scan on this Bitcoin Core to end{part percent}"
    | .stalled percent => s!"the scan has not advanced for a long time{part percent}; still waiting for it"
    | .retrying => "the scan ended without a result; starting it again"
  unless (← last.get) == line do
    last.set line
    say line

/-- Every confirmed vault coin at the tip, in outpoint order, as `reading` asks for it. A composer names
    its vault's network, which this Bitcoin Core must serve (`WTC-3`). -/
def Core.accept (core : Core) (script : ByteArray) (reading : Reading α)
    (network : Option Node.Configuration.Network := none) : Run (Accepted × α) := do
  -- A wrong address or credential is refused here, before the scan's own retries.
  let info ← core.call "getblockchaininfo"
  if let some network := network then
    unless ← read (Node.Backend.identity network info) "chain" do
      throw "this Bitcoin Core does not serve the network of the sealed set"
  if ← read (field info "initialblockdownload" >>= bool) "initialblockdownload" then
    throw "Bitcoin Core is still in its initial block download"
  let scanning ← IO.mkRef true
  interruptible scanning do
    let last ← IO.mkRef ""
    let mut opened : List Nat := []
    repeat
      scanning.modify fun _ => true
      progress last (.running none)
      let terminal := fun failure => !unanswered failure && !Node.Supervisor.busy (.scan script) failure
      let mut inventory ← core.lift (Node.Supervisor.scan core.client script (progress last) (terminal := terminal)
        (limit := replyLimit)) "Bitcoin Core scantxoutset"
      scanning.modify fun _ => false
      say s!"the scan is complete at height {inventory.anchor.height}"
      repeat
        let some current ← { core with meter := none }.walk script inventory
          | say s!"block {inventory.anchor.height} left the active chain; its inventory is discarded"
            break
        let order := fun (a b : Node.Supervisor.Coin) => compareOfLessAndEq a.point.1 b.point.1 |>.then
          (compareOfLessAndEq a.point.2 b.point.2) |>.isLE
        inventory := { current with coins := current.coins.mergeSort order }
        let tip := current.anchor.hash
        if bracketLimit ≤ opened.count tip then
          throw (reading.moved current.anchor.height)
        opened := tip :: opened
        if let some accepted ← core.bracket script reading inventory then return accepted
        say s!"the tip moved during the check at height {current.anchor.height}; that check is discarded"
    throw "unreachable"

/-- The coins with their full creating transactions, each read once from the block that proved it. An
    inventory of any size keeps none of them, so only the coins that a file will spend take memory. -/
def Core.parented (core : Core) (rows : List Row) : Run (List Psbt.Coin) := do
  let mut held : Std.HashMap Nat ByteArray := {}
  let mut coins := []
  for { coin, block, size, .. } in rows do
    let id := CoreTransaction.txidNumber coin.txid
    let parent ← match held.get? id with
      | some parent => pure parent
      | none => do
        let raw ← core.get "getrawtransaction" s!"\"{display id}\",false,\"{display block}\"" (hex := true) fun row => do
          Node.Backend.parseRaw (← hex row) (keepStacks := false)
        unless raw.id == id && raw.bytes.size == size do throw "chain evidence: a coin's transaction changed between two reads"
        pure raw.bytes
    held := held.insert id parent
    coins := { coin with parent } :: coins
  return coins.reverse

/-- The inventory of a command that composes over no mempool. -/
def Core.inventory (core : Core) (script : ByteArray)
    (keep : Accepted → Row → ByteArray → Run ByteArray := fun _ _ _ => pure .empty) : Run Accepted :=
  return (← core.accept script { keep, prove := fun _ _ _ => return some () }).1

/-- Chosen coins from `--coin TXID:VOUT`, or every vault coin when none is named. -/
def Core.chosen (core : Core) (s : Sealed) (args : Args) : Run (Accepted × List Row) := do
  let named ← (args.all "coin").mapM parseOutpoint
  let accepted ← core.inventory s.script fun _ row bytes =>
    return if named.isEmpty || named.contains (row.coin.txid, row.coin.vout) then bytes else .empty
  let mut chosen := if named.isEmpty then accepted.rows else []
  for (txid, vout) in named do
    let row ← need (accepted.rows.find? fun row => row.coin.txid == txid && row.coin.vout == vout)
      s!"{hexEncode (Psbt.reversed txid)}:{vout} is not an unspent confirmed vault coin"
    chosen := chosen ++ [row]
  if chosen.isEmpty then throw "the vault holds no confirmed coin"
  return (accepted, chosen)

end Operator
