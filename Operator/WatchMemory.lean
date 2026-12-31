import Operator.Status

/-! What `watch` remembers of the alerts it consumed, and the file beside the authorization record that
    keeps it for the next run (`OPR-87`, "Consumed events" and "The watch file"). -/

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

/-- Beside the record, so that every command that is given the record can find it. One record can serve two vaults. -/
def filePath (vault : Sealed) (journal : String) : String :=
  s!"{journal}.{String.ofList (vault.manifest.manifestHash.toList.take 16)}.watch"

private def lockPath (path : String) : String := path ++ ".lock"

private def nextPath (path : String) : String := path ++ ".new"

private def folder (path : String) : System.FilePath := (System.FilePath.mk path).parent.getD "."

/-- The last name of a path. Lean's own `fileName` reaches a function that can panic. -/
private def lastName (path : String) : String :=
  let name := (path.splitOn "/").getLastD ""
  if name.isEmpty || name == "." || name == ".." then path else name

/-- Where a path leads, also when nothing is there yet. -/
def target (path : String) : BaseIO String := do
  if let .ok real ← (IO.FS.realPath path).toBaseIO then return real.toString
  let .ok parent ← (IO.FS.realPath (folder path)).toBaseIO | return path
  return (parent / lastName path).toString

/-- Refuses a log that would be written into the record or the watch's own files, before any of them is opened. -/
def checkLog (vault : Sealed) (journal log : Option String) : Run Unit := do
  let (some journal, some log) := (journal, log) | return
  let file := filePath vault journal
  for taken in [journal, file, lockPath file, nextPath file] do
    if (← target log) == (← target taken) then
      throw s!"--log {log} is the record or a file that watch keeps beside it: name another file"

/-- A spend of the last answer has a `+` after its hash. The lines are the watch's own, so a file that does not
    read back to the same text is damaged. -/
private def render (hash : String) (kept : List Kept) : String :=
  let spend := fun (kept : Kept) (id : String) => Json.quote (if kept.listed.contains id then id ++ "+" else id)
  let node := fun (kept : Kept) =>
    s!"\n\{\"cursor\": {kept.cursor}, \"spends\": {Json.array (kept.consumed.map (spend kept))}}"
  s!"\{\"v\": 1, \"manifest_hash\": {Json.quote hash}, \"nodes\": {Json.array (kept.map node)}}\n"

private def parse (text : String) : Option (String × List Kept) := do
  let value ← (StrictJson.parseCold text).toOption
  let hash ← (Json.field value "manifest_hash").bind Json.text
  let kept ← (← (Json.field value "nodes").bind Json.items).toList.mapM fun node => do
    let cursor ← (Json.field node "cursor").bind Json.nat
    let spends ← (← (Json.field node "spends").bind Json.items).toList.mapM Json.text
    let read := spends.map fun spend => (String.ofList (spend.toList.take 64), spend.toList.drop 64 == ['+'])
    guard (read.all (Status.isHash ·.1))
    return { cursor, consumed := read.map (·.1), listed := (read.filter (·.2)).map (·.1) : Kept }
  guard (render hash kept == text)
  return (hash, kept)

/-- The memory of the last run, or an empty one when there is no file yet. -/
def load (vault : Sealed) (path : String) : Run (List Kept) := do
  let nodes := vault.nodes.length
  -- Nothing of the file is read here: only the opened file's kind, owner and mode are judged.
  match ← Node.Secret.readSecretFile path 0 with
  | .error 1 => return List.replicate nodes {}
  | .error 5 | .ok _ => pure ()
  | .error reason => throw (secretFault path 0 reason)
  let bytes ← attempt (Verifier.readAtMost path (4096 + nodes * 2 * Status.queueLimit * 72)) s!"cannot read {path}"
  let some (hash, kept) := (bytes.bind String.fromUTF8?).bind parse
    | throw s!"{path} is damaged. Move it away to start again: the spends that the guardians still list are then told again"
  unless hash == vault.manifest.manifestHash && kept.length == nodes do throw s!"{path} belongs to another vault"
  return kept

@[extern "btc_policy_operator_sync_path"]
private opaque syncPath (path : @& String) : BaseIO Bool := pure false

/-- Replaces the file whole. The new one is on the disk before it takes the name, and the name before this ends. -/
def save (vault : Sealed) (path : String) (kept : List Kept) : Run Unit := do
  let (next, reason) := (nextPath path, s!"cannot replace {path}")
  -- Left by a run that was killed here. The lock keeps every other watch out.
  let _ ← (IO.FS.removeFile next).toBaseIO
  unless ← Node.Secret.writePrivate next (render vault.manifest.manifestHash kept).toUTF8 do throw reason
  unless ← syncPath next do throw reason
  attempt (IO.FS.rename next path) reason
  unless ← syncPath (folder path).toString do throw reason

/-- Whether a file and its name are on the disk. -/
def settled (path : String) : BaseIO Bool := do
  return (← syncPath path) && (← syncPath (folder path).toString)

/-- The lock that keeps a second watch out, on a file that is never replaced. It lasts as long as its handle. -/
def takeLock (path : String) : Run IO.FS.Handle := do
  let path := lockPath path
  let _ ← Node.Secret.createPrivate path
  if let .error reason ← Node.Secret.readSecretFile path 0 then throw (secretFault path 0 reason)
  let handle ← attempt (IO.FS.Handle.mk path .append) s!"cannot open {path}"
  unless ← attempt handle.tryLock s!"cannot lock {path}" do throw s!"another watch holds {path}: one at a time uses a record"
  return handle

/-- `OPR-66`: deletes what the watch kept of the guardians beside this record, and keeps every watch of it out until
    `use` ends, which is told whether a file was there. The lock's own file stays, because a second file of its name
    would hold a second lock. -/
def forget (vault : Sealed) (journal : String) (use : Bool → Run α) : Run α := do
  let path := filePath vault journal
  let open_ := "The rotation is not complete"
  let lock ← tryCatch (takeLock path) fun reason =>
    throw s!"{reason}. End that watch and run this again. {open_}, and nothing was deleted"
  let mut found := false
  try
    for old in [path, nextPath path] do
      match ← (IO.FS.removeFile old).toBaseIO with
      | .ok _ => found := true
      | .error (.noFileOrDirectory ..) => pure ()
      | .error error => throw s!"cannot delete {old}: {error}. {open_}"
    unless ← syncPath (folder path).toString do throw s!"cannot delete {path}. {open_}"
    use found
  finally discard lock.unlock.toBaseIO

end Operator.Watch
