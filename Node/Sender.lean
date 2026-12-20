import Node.Envelope

namespace Node.Sender

inductive Reply where
  | accepted | rejected (reason : String) | unknown | limited (retry : Nat) | transport
  deriving BEq, Repr

def Reply.classify (status : Nat) (body : ByteArray) : Reply := Id.run do
  let tag := ("status", Wire.FieldKind.string body.size)
  let singleton := fun name =>
    match Wire.fields body [tag] with
    | .ok #[field] => field.matches body name
    | _ => false
  match status with
  | 200 => return if singleton "ACCEPTED" then .accepted else .transport
  | 400 =>
    let .ok #[field, reason] := Wire.fields body [tag, ("reason", .string body.size)] | return .transport
    unless field.matches body "REJECTED" do return .transport
    return .rejected ((Envelope.Rejection.codes.find? (reason.matches body)).getD "")
  | 409 => return if singleton "UNKNOWN_CANDIDATE" then .unknown else .transport
  | 429 =>
    if singleton "RATE_LIMITED" then return .limited 1
    let .ok #[field, .uint delay] := Wire.fields body [tag, ("retry_after_secs", .uint (2^53))]
      | return .transport
    return if field.matches body "RATE_LIMITED" then .limited delay else .transport
  | _ => return .transport

end Node.Sender
