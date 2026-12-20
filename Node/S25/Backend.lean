import Node.Backend
import S25Core.Ingress

namespace Node.S25Backend

open S25

private def chainCoin (client : Rpc.Client) (script : Bytes) (point : Outpoint) : Http.Call (Option Coin) := do
  let some (creator, some block) ← Backend.transaction client point.txid | return none
  let some (_, mtp) ← Backend.activeHeader client block | return none
  let some output := creator.tx.outputs[point.index]? | throw .malformed
  return some ⟨⟨point, output.amount, output.script.data.toList, script⟩, some mtp⟩

private def read (client : Rpc.Client) (script : Bytes) (refresh : Bool) (groups : List (List Outpoint)) :
    Http.Call ChainView := do
  let before ← Backend.tip client
  let rows ← groups.flatMapM fun inputs => do
    let rows ← Backend.prevouts client (inputs.map (fun point => (point.txid, point.index)))
    unless rows.length == inputs.length do throw .malformed
    return inputs.zip rows
  let inputs := groups.flatten
  let mut coins := []
  let mut unavailable := []
  for (point, output) in rows do
    if refresh then
      if let some coin ← chainCoin client script point then
        coins := coin :: coins
      else if let some output := output then
        let fact : InputFact := ⟨point, output.value.amount, output.value.script.data.toList, script⟩
        coins := ⟨fact, none⟩ :: coins
      if output.isNone then unavailable := point :: unavailable
    else if let some output := output.filter (·.confirmed) then
      let fact : InputFact := ⟨point, output.value.amount, output.value.script.data.toList, script⟩
      coins := ⟨fact, none⟩ :: coins
    else unavailable := point :: unavailable
  let replacement ← if refresh && !unavailable.isEmpty then do
      let spenders ← Backend.spenders client (inputs.map (fun point => (point.txid, point.index)))
      let resident := spenders.head?.join
      if resident.isSome && spenders.all (· == resident) then pure resident else pure none
    else pure none
  let tipMtp ← if refresh then do
      let some (tip, mtp) ← Backend.activeHeader client before.hash | throw .stale
      unless tip == before do throw .stale
      pure (some mtp)
    else pure none
  unless (← Backend.tip client) == before do throw .stale
  return { stamp := before.hash, fresh := true, prevouts := coins, tipMtp := tipMtp
           unconfirmedClaims := unavailable, allowedReplacement := replacement }

/-- A failed or interrupted read contributes no backend evidence. The holder
    owns the refusal and the provisional reservation cleanup at registration. -/
def preflight (client : Rpc.Client) (script : Bytes) (refresh : Bool) (groups : List (List Outpoint)) :
    IO ChainView := do
  return (← (read client script refresh groups).run).toOption.getD {}

end Node.S25Backend
