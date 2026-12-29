import Node.Envelope

namespace Node.Sender

inductive Reply where
  | accepted | rejected (reason : String) | unknown | limited (retry : Nat) | transport
  deriving BEq, Repr

/-- A peer's answer read by its status and the members that status defines. Any other member is
    ignored, whatever its value (`WIR-4`), so a peer may add one without its answer being lost. -/
def Reply.classify (status : Nat) (body : ByteArray) : Reply := Id.run do
  let own := match status with
    | 400 => [("reason", Wire.FieldKind.string body.size)]
    | 429 => [("retry_after_secs", .uint (2^53))]
    | _ => []
  let .ok values := Wire.replyFields body (("status", .string body.size) :: own) | return .transport
  let some (some tag) := values[0]? | return .transport
  let own : Option Wire.Field := values[1]?.join
  match status with
  | 200 => return if tag.matches body "ACCEPTED" then .accepted else .transport
  | 400 =>
    let some reason := own | return .transport
    unless tag.matches body "REJECTED" do return .transport
    return .rejected ((Envelope.Rejection.codes.find? (reason.matches body)).getD "")
  | 409 => return if tag.matches body "UNKNOWN_CANDIDATE" then .unknown else .transport
  | 429 =>
    unless tag.matches body "RATE_LIMITED" do return .transport
    return match own with
      | some (.uint delay) => .limited delay
      | _ => .limited 1
  | _ => return .transport

end Node.Sender
