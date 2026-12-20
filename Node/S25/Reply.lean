import Node.Channel

namespace Node.S25Reply

open Lean

private def name [Repr α] (value : α) : String :=
  (reprStr value).splitOn "." |>.getLastD ""

private def fault : S25.FaultEntry → Json
  | .input index code => .mkObj [("input", toJson index), ("code", .str (name code))]
  | .output index code => .mkObj [("output", toJson index), ("code", .str (name code))]

private def faults (value : S25.Faults) : Json :=
  .mkObj [("tx", .str (name value.tx)), ("entries", .arr ((value.entries.take 32).map fault).toArray),
    ("truncated", toJson (value.truncated || value.entries.length > 32))]

def encode (policy : S25.Policy) (surface : S25.Surface) (obs : S25.PublicObs) : Routes.Reply :=
  let status := obs.status
  match obs.body with
  | .reply (.refused value) =>
    let fields := [("code", Json.str (name value.code)), ("check", .str value.check), ("detail", .str value.detail)]
    .json status (.mkObj [("refusal", .mkObj (fields ++ value.faults.toList.map (fun f => ("faults", faults f))))])
  | .reply (.accepted principal _ fireAt firstSeen) =>
    .json status (.mkObj [("accepted", .mkObj [("commitment_id", .str (Routes.commitmentHex principal)),
      ("first_seen", toJson firstSeen), ("remaining_secs", toJson (fireAt - firstSeen))])])
  | .reply (.rejected reason) =>
    .json status (.mkObj [("status", .str "REJECTED"), ("reason", .str (name reason))])
  | .reply (.rateLimited seconds) =>
    .json status (.mkObj [("status", .str "RATE_LIMITED"), ("retry_after_secs", toJson seconds)])
  | .reply .unknownCandidate => .json status (.mkObj [("status", .str "UNKNOWN_CANDIDATE")])
  | .reply (.error .messageFit _) =>
    .error status s!"request envelope exceeds max_msg_bytes ({policy.maxMessage} bytes)"
  | .reply (.error .malformed _) => .error status "request PSBT could not be decoded"
  | .reply (.error _ detail) => .error status (detail.getD "request failed")
  | .reply .timeout => .error status "request deadline exceeded"
  | .reply .ok => if surface == .channel then .json status (.mkObj [("status", .str "ACCEPTED")]) else ⟨status, .empty⟩
  | _ => ⟨status, .empty⟩

end Node.S25Reply
