import Node.Routes
import Node.Envelope

namespace Node.Channel

open Lean

def accepted : Routes.Reply :=
  .json 200 (.mkObj [("status", .str "ACCEPTED")])

def rejected (reason : Envelope.Rejection) : Routes.Reply :=
  .json 400 (.mkObj [("status", .str "REJECTED"), ("reason", .str reason.code)])

def unknown : Routes.Reply :=
  .json 409 (.mkObj [("status", .str "UNKNOWN_CANDIDATE")])

def limited (seconds : Nat) : Routes.Reply :=
  .json 429 (.mkObj [("status", .str "RATE_LIMITED"), ("retry_after_secs", toJson seconds)])

def failed : Routes.Reply :=
  .error 500 "channel task failed unexpectedly"

inductive Read where
  | body (data : ByteArray)
  | timeout | malformed

end Node.Channel
