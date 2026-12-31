import Operator.Common

/-! `OPR-54`: the authorization record, an append-only local file. Every submitting command adds one
    line before its first request byte, so no poll can meet a commitment of this coordinator that the
    record does not hold yet. Nothing protects it from a coordinator that is already hostile. -/

namespace Operator.Record

open Verifier

structure Entry where
  id : String
  /-- The unsigned txids in request order, as Bitcoin Core prints them. -/
  txids : List String
  /-- What the operator read before the request was sent. -/
  display : String
  /-- The wall clock, in Unix seconds. -/
  time : Nat
  /-- A Spend's inputs in transaction order, each as the transaction holds it: 32 bytes of txid and
      4 of index. This field is private and reaches no diagnostic (`OPR-8`). -/
  outpoints : Option (List ByteArray)

private def Entry.line (entry : Entry) : String :=
  Json.row ([("v", "1"), ("commitment_id", Json.quote entry.id),
    ("txids", Json.array (entry.txids.map Json.quote)), ("display", Json.quote entry.display),
    ("time", toString entry.time)] ++
    (entry.outpoints.map fun points => ("outpoints_v1", Json.array (points.map (Json.quote ∘ hexEncode)))).toList)

/-- Adds one whole line. A new file is owner-only from the start, and a line that was cut short stays by itself. -/
def append (path line : String) : IO Unit := do
  let _ ← Node.Secret.createPrivate path
  let file ← IO.FS.Handle.mk path .append
  file.lock
  let known ← IO.FS.readBinFile path
  let start := if known.data.back?.all (· == 10) then "" else "\n"
  file.putStr s!"{start}{line}\n"
  file.flush

def add (path : String) (entry : Entry) : Run Unit :=
  attempt (append path entry.line) s!"nothing was sent: cannot write the journal {path}"

/-- Every line that reads as a JSON object. The others are passed over. -/
def objects (text : String) : List StrictJson.Value :=
  (text.splitOn "\n").filterMap fun line =>
    if line.toList.head? == some '{' then (StrictJson.parse line).toOption else none

/-- What a record explains: the commitment ids and the transaction ids it holds. -/
structure Held where
  ids : List String := []
  txids : List String := []

/-- Reads a record. A line of an earlier version is the commitment id alone. A line that does not read as
    this version's gives nothing, so its commitment and its spends are reported as unrecognized. -/
def read (text : String) : Held :=
  let entries := (text.splitOn "\n").filterMap fun line =>
    if line == "" then none
    else if line.toList.head? != some '{' then some (line, [])
    else do
      let value ← (StrictJson.parse line).toOption
      guard ((Json.field value "v").bind Json.nat == some 1)
      let id ← (Json.field value "commitment_id").bind Json.text
      return (id, (((Json.field value "txids").bind Json.items).getD #[]).toList.filterMap Json.text)
  { ids := entries.map (·.1), txids := entries.flatMap (·.2) }

end Operator.Record
