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

/-- One vault coin with the median time past of the block before it, which its lock counts from. -/
structure Row where
  coin : Psbt.Coin
  since : Nat

/-- Every confirmed vault coin at one tip, each proved by its own chain evidence. -/
structure Accepted where
  height : Nat
  /-- The tip's median time past. -/
  time : Nat
  rows : List Row

/-- Progress goes to the error stream. The result alone goes to standard output. -/
private def say (text : String) : IO Unit := discard (IO.eprintln text).toBaseIO

/-- At most this many brackets open at one tip. -/
def bracketLimit : Nat := 3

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

/-- One read that an unanswered call does not end: it proves nothing, so the same call is repeated. -/
private def persist (core : Core) (what : String) (call : Node.Http.Call α) : Run α := do
  let pace ← IO.mkRef ({} : Pace)
  repeat
    match ← call.run with
    | .ok value => return value
    | .error failure =>
      unless unanswered failure do throw s!"{what} failed: {core.explain failure}"
      say s!"{what}: Bitcoin Core did not answer ({core.explain failure}); asking again"
      pause core.client pace
  throw "unreachable"

private def Core.ask (core : Core) (method params : String) (decode : J → Node.BackendJson.Read α) : Run α :=
  persist core s!"Bitcoin Core {method}" do
    liftExcept (decode (← Node.Rpc.call core.client method params "" replyLimit))

private def Core.best (core : Core) : Run Nat := core.ask "getbestblockhash" "" hash

private def Core.at (core : Core) (height : Nat) : Run (Option Nat) :=
  persist core "Bitcoin Core getblockhash" (Backend.blockHash core.client height)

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

/-- Brings the inventory to the tip. `none` is proof that its block left the active chain. -/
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
    let bytes ← core.ask "getblock" s!"\"{display id}\",0" hex
    let (parent, txs) ← read (Node.Backend.readRawBlock id bytes) s!"block {height} does not match its hash or merkle root"
    unless parent == anchor.hash do
      unless ← core.holds anchor do return none
      throw s!"block {height} does not follow block {anchor.height}, which is still active"
    inventory := ⟨⟨height, id⟩, applyBlock script height inventory.coins txs⟩
    pace.set {}
    if (height - start.anchor.height) % 144 == 0 then say s!"walking the new blocks: height {height}"
  throw "unreachable"

/-- A header on the active chain: its median time past and its parent. -/
private def Core.header (core : Core) (id height : Nat) : Run (Nat × Option Nat) :=
  core.ask "getblockheader" s!"\"{display id}\"" fun row => do
    unless (← field row "hash" >>= hash) == id && (← field row "height" >>= nat) == height &&
        0 < (← field row "confirmations" >>= int) do throw .malformed
    return (← field row "mediantime" >>= nat, ← (Node.BackendJson.field? row "previousblockhash").mapM hash)

/-- One coin proved from the block that made it, never from a mempool-inclusive read. Its creating
    transaction is kept when `keep` asks for it. -/
private def Core.evidence (core : Core) (script : ByteArray) (keep : Node.Backend.Point → Bool)
    (coin : Node.Supervisor.Coin) : Run Row := do
  let name := s!"{display coin.point.1}:{coin.point.2}"
  let some id ← core.at coin.height | throw s!"coin {name}: no active block at its height {coin.height}"
  let raw ← core.ask "getrawtransaction" s!"\"{display coin.point.1}\",false,\"{display id}\"" fun row => do
    Node.Backend.parseRaw (← hex row) (keepStacks := false)
  unless raw.id == coin.point.1 && raw.tx.outputs[coin.point.2]? == some ⟨coin.amount, script⟩ do
    throw s!"coin {name}: its transaction does not make this output"
  let (time, parent) ← core.header id coin.height
  let since ← if coin.height == 0 then pure time else do
    let some before ← core.at (coin.height - 1) | throw s!"coin {name}: no active block below its height"
    unless parent == some before do throw s!"coin {name}: the block below its height is not its block's parent"
    let (time, _) ← core.header before (coin.height - 1)
    pure time
  let parent := if keep coin.point then raw.bytes else .empty
  return ⟨⟨Node.BackendJson.le 32 coin.point.1, coin.point.2, coin.amount, coin.height, parent⟩, since⟩

/-- One bracket at the inventory's block. `none` is an observed move of the tip, which discards
    every read of the bracket. Any other failure refuses the whole inventory. -/
private def Core.bracket (core : Core) (script : ByteArray) (keep : Node.Backend.Point → Bool) (inventory : Inventory) :
    Run (Option Accepted) := do
  let anchor := inventory.anchor
  let (tip, downloading) ← core.ask "getblockchaininfo" "" fun info => do
    let tip : Backend.Anchor := ⟨← field info "blocks" >>= nat, ← field info "bestblockhash" >>= hash⟩
    return (tip, ← field info "initialblockdownload" >>= bool)
  if downloading then throw "Bitcoin Core is still in its initial block download"
  unless tip == anchor && (← core.best) == anchor.hash do return none
  let (time, _) ← core.header anchor.hash anchor.height
  let rows ← inventory.coins.mapM (core.evidence script keep)
  unless (← core.best) == anchor.hash do return none
  return some ⟨anchor.height, time, rows⟩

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

/-- Every confirmed vault coin at the tip, in outpoint order. -/
def Core.inventory (core : Core) (script : ByteArray) (keep : Node.Backend.Point → Bool := fun _ => false) :
    Run Accepted := do
  -- A wrong address or credential is refused here, before the scan's own retries.
  let info ← core.call "getblockchaininfo"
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
        let some current ← core.walk script inventory
          | say s!"block {inventory.anchor.height} left the active chain; its inventory is discarded"
            break
        let order := fun (a b : Node.Supervisor.Coin) => compareOfLessAndEq a.point.1 b.point.1 |>.then
          (compareOfLessAndEq a.point.2 b.point.2) |>.isLE
        inventory := { current with coins := current.coins.mergeSort order }
        let tip := current.anchor.hash
        if bracketLimit ≤ opened.count tip then
          throw s!"chain evidence: Bitcoin Core reported a moved tip {bracketLimit} times at block {current.anchor.height}"
        opened := tip :: opened
        if let some accepted ← core.bracket script keep inventory then return accepted
        say s!"the tip moved during the check at height {current.anchor.height}; that check is discarded"
    throw "unreachable"

/-- Chosen coins from `--coin TXID:VOUT`, or every vault coin when none is named. -/
def Core.chosen (core : Core) (s : Sealed) (args : Args) : Run (Accepted × List Row) := do
  let named ← (args.all "coin").mapM parseOutpoint
  let accepted ← core.inventory s.script fun point =>
    named.isEmpty || named.any fun (txid, vout) => (CoreTransaction.txidNumber txid, vout) == point
  let mut chosen := if named.isEmpty then accepted.rows else []
  for (txid, vout) in named do
    let row ← need (accepted.rows.find? fun row => row.coin.txid == txid && row.coin.vout == vout)
      s!"{hexEncode (Psbt.reversed txid)}:{vout} is not an unspent confirmed vault coin"
    chosen := chosen ++ [row]
  if chosen.isEmpty then throw "the vault holds no confirmed coin"
  return (accepted, chosen)

end Operator
