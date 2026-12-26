import Node.Backend
import S25Core.Ingress

namespace Node.S25Backend

open S25

/-- `WTC-10`'s bracket: the same named reads twice between two reads of the tip, with `between` after
    the first. Both must agree. -/
def bracket [BEq α] (client : Rpc.Client) (tip : Backend.Anchor) (collect : Http.Call α) (between : Http.Call β) :
    Http.Call (α × β) := do
  let first ← collect
  let value ← between
  unless (← collect) == first && (← Backend.tip client) == tip do throw .stale
  return (first, value)

/-- The median time of the block an output of this depth confirmed in. -/
private def confirmedAt (client : Rpc.Client) (tip : Backend.Anchor) (depth : Nat) : Http.Call Nat := do
  let height := tip.height + 1 - depth
  let some id ← Backend.blockHash client height | throw .stale
  let some (block, mtp) ← Backend.activeHeader client id | throw .stale
  unless block.height == height do throw .stale
  return mtp

private def read (client : Rpc.Client) (script : Bytes) (refresh : Bool) (inputs : List Outpoint) :
    Http.Call ChainView := do
  let points := inputs.map fun point => (point.txid, point.index)
  let tip ← Backend.tip client
  let collect := do
    let live ← Backend.prevouts client points
    if !refresh then return (live, live, [])
    -- WTC-24: a replaced Refresh hides its inputs in the mempool's view. The chain's own view and the
    -- one transaction that spends them ground these.
    let spenders ← if live.all (·.isSome) then pure [] else Backend.spenders client points
    return (live, ← Backend.prevouts client points (mempool := false), spenders)
  let ((live, mined, spenders), _) ← bracket client tip collect (pure ())
  unless live.length == inputs.length && mined.length == inputs.length do throw .malformed
  let mut coins := []
  let mut unavailable := []
  for point in inputs, now in live, base in mined do
    let coin := fun (output : Backend.Output) mtp => (⟨⟨point, output.value.amount, output.value.script.data.toList, script⟩, mtp⟩ : Coin)
    if refresh then
      if let some output := base.filter (·.confirmed) then
        coins := coin output (some (← confirmedAt client tip output.depth)) :: coins
      else if let some output := now then coins := coin output none :: coins
      if now.isNone then unavailable := point :: unavailable
    else if let some output := now.filter (·.confirmed) then coins := coin output none :: coins
    else unavailable := point :: unavailable
  let resident := spenders.head?.join.filter fun id => spenders.all (· == some id)
  let tipMtp ← if refresh then some <$> confirmedAt client tip 1 else pure none
  unless (← Backend.tip client) == tip do throw .stale
  return { stamp := tip.hash, fresh := true, prevouts := coins, tipMtp
           unconfirmedClaims := unavailable, allowedReplacement := resident }

/-- A failed or interrupted read contributes no backend evidence. The holder
    owns the refusal and the provisional reservation cleanup at registration. -/
def preflight (client : Rpc.Client) (script : Bytes) (refresh : Bool) (groups : List (List Outpoint)) :
    IO ChainView := do
  return (← (read client script refresh groups.flatten.eraseDups).run).toOption.getD {}

end Node.S25Backend
