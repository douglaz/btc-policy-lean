import Node.BackendJson
import Node.Routes
import S25Core.Node

namespace Node.Events

open Lean

def watchFields (txid : Nat) (point : S25.Outpoint) (script : S25.Bytes) (recovery : Bool) :
    String × String × String × String :=
  let kind := if recovery then "RECOVERY_PATH_SPEND" else "UNRECOGNIZED_SPEND"
  (kind, BackendJson.display txid, s!"{BackendJson.display point.txid}:{point.index}", Verifier.hexEncode ⟨script.toArray⟩)

private def json : S25.Alert → Json
  | .watch spend point bytes recovery =>
    let (kind, txid, outpoint, script) := watchFields spend point bytes recovery
    .mkObj [("kind", .str kind), ("spend_txid", .str txid), ("outpoint", .str outpoint),
      ("script", .str script)]
  | .stale peer _ count skew =>
    .mkObj [("kind", .str "CHANNEL_FRESHNESS_REJECT"), ("peer_node_id", toJson peer),
      ("reject_count", toJson count), ("skew_secs", toJson skew)]

def view (state : S25.NodeState) (since : Nat) : S25.ObservationBody :=
  S25.Node.projectedBody state { rawWall := 0, nowEff := 0, nowMono := 0, chanHighWater := 0 } .ok (.events since)

theorem view_agrees (state : S25.NodeState) (since : Nat) :
    view state since = .events (state.alerts.filter (fun entry => since < entry.seq)) state.alertCursor := rfl

def reply : S25.ObservationBody → Routes.Reply
  | .events entries cursor =>
    .json 200 (.mkObj [("alerts", .arr (entries.map (json ∘ S25.AlertEntry.event)).toArray),
      ("cursor", toJson cursor)])
  | _ => .error 500 "alert observation failed"

end Node.Events
