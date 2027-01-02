import Node.Routes
import Node.Poison
import S25Core.Node
import Std.Sync.Mutex

namespace Node.Health

open Lean

def view (latches : Poison.Snapshot) (generation wallet : Bool) : S25.ObservationBody :=
  S25.Node.projectedBody
    { lockedDown := latches.locked, poisoned := latches.poisoned, lastDeadlineTick := latches.heartbeat }
    { rawWall := 0, nowEff := 0, nowMono := 0, chanHighWater := 0,
      generationClaimed := generation, vaultWalletServing := wallet } .ok .health

theorem view_agrees (latches : Poison.Snapshot) (generation wallet : Bool) :
    view latches generation wallet = .health true latches.locked latches.heartbeat generation wallet := rfl

/-- One peer's standing delivery report: whether an attempt since its last reply went
    unanswered, and the wall second at which a message to it was first given up since. -/
structure PeerRow where
  member : Nat
  unanswered : Bool := false
  failingSince : Option Nat := none
  partialDeadline : Option Nat := none

/-- The peer-delivery report of the routable form. It is fed by transport outcomes alone: a
    reply of any kind clears a peer's row, and a message given up at its deadline with the
    last attempt unanswered raises it. No request content, PIN class or arm state reaches it. -/
structure Peers where
  private mk ::
  private rows : IO.Ref (List PeerRow)
  private writers : Std.Mutex Unit

def Peers.create (members : List Nat) : BaseIO Peers :=
  return ⟨← IO.mkRef (members.map ({ member := · })), ← Std.Mutex.new ()⟩

private def Peers.update (peers : Peers) (change : PeerRow → PeerRow) : BaseIO Unit :=
  peers.writers.atomically (peers.rows.modify (·.map change))

def Peers.attempted (peers : Peers) (member : Nat) (answered : Bool)
    (partialDeadline : Option Nat := none) : BaseIO Unit :=
  peers.update fun row =>
    if row.member != member then row
    else if answered then { member }
    else
      let due := partialDeadline.map fun deadline => min deadline (row.partialDeadline.getD deadline)
      { row with unanswered := true, partialDeadline := due <|> row.partialDeadline }

def Peers.gaveUp (peers : Peers) (member : Nat) (wall : Nat) : BaseIO Unit :=
  peers.update fun row =>
    if row.member == member && row.unanswered then { row with failingSince := row.failingSince <|> some wall }
    else row

/-- A peer reply clears the pending deadline, so only the earliest unanswered partial's
    deadline need be kept. A partial cannot be retried after its original deadline. -/
def Peers.expirePartials (peers : Peers) (wall : Nat) : BaseIO Unit :=
  peers.update fun row =>
    if row.partialDeadline.any (· < wall) then
      { row with partialDeadline := none, failingSince := row.failingSince <|> some wall }
    else row

def Peers.report (peers : Peers) : BaseIO Json := do
  return .arr ((← peers.rows.get).map fun row => Json.mkObj [("member", toJson row.member),
    ("ok", toJson row.failingSince.isNone), ("failing_since", toJson row.failingSince)]).toArray

/-- `vault_chain_sync` is outside the core's observation. `peers` is present under the routable
    form only. -/
def reply (body : S25.ObservationBody) (chain : Json) (attempt : String) (historyUsed : Nat) (peers : Option Json := none) : Routes.Reply :=
  match body with
  | .health serving locked heartbeat _ wallet =>
    .json 200 (.mkObj ([("serving", toJson serving), ("locked_down", toJson locked),
      ("last_deadline_tick", toJson heartbeat), ("setup_attempt", toJson attempt),
      ("vault_wallet_serving", toJson wallet), ("vault_chain_sync", chain), ("history_used", toJson historyUsed)] ++ peers.toList.map (("peers", ·))))
  | _ => .error 500 "health observation failed"

end Node.Health
