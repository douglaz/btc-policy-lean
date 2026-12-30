import Node.Http

/-! `API-26`: the places a routable listener keeps for the other members. A place is assigned when a
connection arrives, by its source address alone and before the handshake. The address gives a place
and no authority. -/

namespace Node.Share

open Verifier

/-- The addresses the other members connect from: the IP literals their endpoints pin, and for each
    host name what this node's last successful lookup of it gave. -/
structure Book where
  members : List (Nat × List SocketAddress.Endpoint) := []
  names : List (String × IO.Ref (Array String)) := []

/-- The members and their endpoints as the manifest pins them, in node-id order. -/
def Book.create (members : List (Nat × List String)) : BaseIO Book := do
  let members := members.map fun (id, endpoints) => (id, endpoints.filterMap SocketAddress.parse)
  let names := (members.flatMap (·.2)).filter (·.kind == .name) |>.map (·.host) |>.eraseDups
  return { members, names := ← names.mapM fun name => return (name, ← IO.mkRef #[]) }

/-- Where a lookup of `host` leaves the addresses it found. -/
def Book.cell (book : Book) (host : String) : BaseIO (IO.Ref (Array String)) :=
  (book.names.lookup host).getDM (IO.mkRef #[])

/-- Looks each name up once, on a thread of its own. A name that gives nothing leaves its member
    without an address, and nothing waits for it. What a dial found meanwhile is newer and stays. -/
def Book.lookup (book : Book) : BaseIO Unit := do
  for (name, cell) in book.names do
    discard <| BaseIO.asTask (prio := .dedicated) do
      let found ← Http.resolveHost name
      cell.modify fun held => if held.isEmpty then found else held

/-- The members whose address `source` is, in node-id order. It reads what earlier lookups left and
    starts none. -/
def Book.claims (book : Book) (source : String) : BaseIO (List Nat) := do
  let some source := SocketAddress.address source | return []
  let known ← book.names.mapM fun (name, cell) => return (name, ← cell.get)
  return book.members.filterMap fun (id, endpoints) =>
    let texts := endpoints.flatMap fun endpoint =>
      if endpoint.kind == .name then ((known.lookup endpoint.host).getD #[]).toList else [endpoint.host]
    if texts.any (SocketAddress.address · == some source) then some id else none

inductive Place where
  | common
  | member (id : Nat)
  deriving BEq

/-- How many places anyone may take, and how many more each member may. -/
structure Limits where
  common : Nat
  each : Nat := 0

/-- The place of an arrival that `claims` names the members of, when `held` are taken. -/
def Limits.assign (limits : Limits) (held : List Place) (claims : List Nat) : Option Place :=
  if held.count .common < limits.common then some .common
  else (claims.map Place.member).find? (held.count · < limits.each)

end Node.Share
