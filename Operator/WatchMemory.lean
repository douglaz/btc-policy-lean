import Operator.Status

/-! What `watch` remembers of the alerts it consumed (`OPR-87`, "Consumed events"). -/

namespace Operator.Watch

open Verifier

/-- What is kept of one guardian's alert queue. A spend is known by the SHA-256 of its three members, so
    nothing here is a text that the guardian chose. -/
structure Kept where
  /-- The last cursor read. -/
  cursor : Nat := 0
  /-- The consumed spends, the last consumed first. -/
  consumed : List String := []
  /-- The spends of the last readable answer. -/
  listed : List String := []

private def digest (spend : Status.Spend) : String :=
  hexEncode (sha256 s!"{spend.kind}\n{spend.txid}\n{spend.outpoint}".toUTF8)

/-- What one readable answer gives. -/
structure Consumed where
  kept : Kept
  /-- The spends that were not consumed before. -/
  fresh : List (Status.Spend × String)
  /-- Why events were lost, when some were. -/
  gap : Option String

/-- Every listed spend stays, wherever it stands, and as many of the others as a queue can hold. -/
private def retain (listed consumed : List String) : List String :=
  (consumed.foldl (init := (([] : List String), 0)) fun (kept, others) id =>
    if listed.contains id then (id :: kept, others)
    else if others < Status.queueLimit then (id :: kept, others + 1) else (kept, others)).1.reverse

/-- The queue dropped `cursor - held` numbers in all. When that is above the last cursor, one of them is later
    than every event read before. No single process gives a lower cursor than before (`API-18`). -/
def Kept.consume (last : Kept) (queue : Status.Queue) : Consumed :=
  let spends := queue.spends.map fun spend => (spend, digest spend)
  let listed := (spends.map (·.2)).eraseDups
  let fresh := spends.filter (!last.consumed.contains ·.2)
  let gap := if queue.cursor < last.cursor then some "cursor went back"
    else if last.cursor < queue.cursor - queue.held then some "alerts dropped" else none
  let consumed := retain listed ((fresh.map (·.2)).eraseDups ++ last.consumed)
  { kept := { cursor := queue.cursor, consumed, listed }, fresh, gap }

end Operator.Watch
