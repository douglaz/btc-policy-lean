import Node.Routes
import S25Core.Node

namespace Node.Pending

open Lean

def busy : Routes.Reply := .error 429 "pending query already in progress"
def failed : Routes.Reply := .error 500 "pending snapshot failed"

def reply (ids : List Nat) : Routes.Reply :=
  .json 200 (.mkObj [("pending", toJson (ids.map Routes.commitmentHex))])

end Node.Pending
