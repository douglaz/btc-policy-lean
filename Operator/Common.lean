import Node.Config
import Verifier.Reader
import Verifier.StrictJson

/-! Shared pieces of the operator kit: its failure type, flags, files and JSON. -/

namespace Operator

open Verifier (hexDecode hexEncode)
open Verifier.StrictJson (Value)

/-- A step that fails with the one line the operator reads. -/
abbrev Run := ExceptT String IO

def refuse (reason : String) : Run α := throw reason

def need (value : Option α) (reason : String) : Run α :=
  match value with
  | some value => pure value
  | none => throw reason

def attempt (action : IO α) (reason : String) : Run α := do
  match ← action.toBaseIO with
  | .ok value => return value
  | .error error => throw s!"{reason}: {error}"

private def misused : String := "usage: "

/-- `OPR-4`, `OPR-5`: a fault in the command line itself, which `Main` tells with the usage and exit 2. -/
def misuse (reason : String) : Run α := throw (misused ++ reason)

/-- The item at `index`. A list's own index instance carries a panicking accessor, so the kit
    never uses it. -/
def item? (list : List α) (index : Nat) : Option α := (list.drop index).head?

/-- Whether `text` begins with `start`, compared by characters. -/
def begins (text start : String) : Bool := start.toList.isPrefixOf text.toList

/-- What `misuse` was given, where `reason` is such a fault. -/
def misuse? (reason : String) : Option String :=
  if begins reason misused then some (String.ofList (reason.toList.drop misused.length)) else none

/-- `--name value` pairs after the positional words. -/
structure Args where
  words : List String := []
  flags : List (String × String) := []

/-- `switches` name the flags that take no value; each is recorded with an empty one. -/
def Args.parseWith (switches : List String) : List String → Option Args
  | [] => some {}
  | name :: rest =>
    if begins name "--" then
      let flag := String.ofList (name.toList.drop 2)
      if switches.contains flag then
        (Args.parseWith switches rest).map fun args => { args with flags := (flag, "") :: args.flags }
      else match rest with
        | value :: rest => (Args.parseWith switches rest).map fun args => { args with flags := (flag, value) :: args.flags }
        | [] => none
    else (Args.parseWith switches rest).map fun args => { args with words := name :: args.words }

def Args.parse : List String → Option Args := Args.parseWith []

def Args.all (args : Args) (name : String) : List String :=
  (args.flags.filter (·.1 == name)).map (·.2)

def Args.opt (args : Args) (name : String) : Run (Option String) :=
  match args.all name with
  | [] => pure none
  | [value] => pure (some value)
  | _ => misuse s!"--{name} given more than once"

def Args.one (args : Args) (name : String) : Run String := do
  (← args.opt name).getDM (misuse s!"--{name} is required")

private def whole (name value : String) : Run Nat :=
  value.toNat?.getDM (misuse s!"--{name} must be a whole number")

def Args.nat (args : Args) (name : String) : Run Nat := do
  whole name (← args.one name)

/-- An optional number. One that does not parse is refused, never replaced by a default. -/
def Args.optNat (args : Args) (name : String) : Run (Option Nat) := do
  (← args.opt name).mapM (whole name)

def Args.only (args : Args) (words : Nat) (names : List String) : Run Unit := do
  unless args.words.length == words do misuse "unexpected argument"
  for (name, _) in args.flags do
    unless names.contains name do misuse s!"unknown option --{name}"

def readText (path : String) : Run String :=
  attempt (IO.FS.readFile path) s!"cannot read {path}"

/-- `MAN-33`: the most bytes a listed artifact may hold, by its name in the set. -/
def artifactLimit (name : String) : Option Nat :=
  let shared : List Verifier.Artifact := [.manifest, .descriptor, .walletId, .manifestHash, .coordinatorKey, .walletPolicy, .backupIndex]
  match shared.find? (·.filename == name) with
  | some file => some file.limit
  | none =>
    if name == "ceremony.json" || begins name "node-" then some Node.Configuration.maxBytes
    else if name == "descriptor-backup.json" then some 16384
    else if begins name "endorsement-" then some 256 else none

/-- Refuses the bytes of a listed artifact over its limit, before they are parsed or written. -/
def withinLimit (name : String) (bytes : Option ByteArray) : Run ByteArray := do
  let limit := (artifactLimit name).getD 0
  let some bytes := bytes | throw s!"{name}: larger than the {limit} bytes MAN-33 allows"
  if (artifactLimit name).any (bytes.size > ·) then throw s!"{name}: larger than the {limit} bytes MAN-33 allows"
  return bytes

/-- The bytes of the listed artifact `name`, which may be read from a copy under another path. -/
def readArtifact (path : System.FilePath) (name : String) (missing := s!"cannot read {path}") : Run ByteArray := do
  withinLimit name (← attempt (Verifier.readAtMost path ((artifactLimit name).getD 0)) missing)

def readArtifactText (path : System.FilePath) (name : String) : Run String := do
  need (String.fromUTF8? (← readArtifact path name)) s!"{name} is not UTF-8 text"

/-- The bytes of a listed artifact in a regular file. A link, a folder or a named pipe is refused
    before it is opened, since opening a pipe waits for its writer. `missing` is the refusal of a
    file that is not there or cannot be read. -/
def readRegular (path : System.FilePath) (name missing irregular : String) : Run ByteArray := do
  let info ← attempt path.symlinkMetadata missing
  unless info.type == .file do throw irregular
  readArtifact path name missing

/-- A file's one line, without its line end. -/
def readLine (path : String) : Run String :=
  return (← readText path).trimAscii.toString

/-- One file from its parts in order. Large parts are never joined in memory. The flush reports a full disk,
    which closing the file does not. -/
def writeParts (path : System.FilePath) (parts : List String) : Run Unit :=
  attempt (IO.FS.withFile path .write fun file => do parts.forM file.putStr; file.flush) s!"cannot write {path}"

def writeText (path : System.FilePath) (text : String) : Run Unit := writeParts path [text]

/-- A path that holds nothing yet and where this program can make a file, tried before a long scan. -/
def newFile (path : String) : Run Unit := do
  discard <| attempt (IO.FS.Handle.mk path .writeNew) s!"cannot make the new file {path}: --out names one that is not there yet"
  attempt (IO.FS.removeFile path) s!"cannot make the new file {path}"

/-- A new file whole, or none. -/
def writeNew (path text : String) : Run Unit := do
  let file ← attempt (IO.FS.Handle.mk path .writeNew) s!"cannot make the new file {path}"
  tryCatch (attempt (do file.putStr text; file.flush) s!"cannot write {path}") fun reason => do
    let _ ← (IO.FS.removeFile path).toBaseIO
    throw reason

def hexBytes (text : String) (size : Nat) (what : String) : Run ByteArray := do
  let some bytes := hexDecode text | throw s!"{what} is not hex"
  unless bytes.size == size && hexEncode bytes == text do throw s!"{what} must be {size} bytes of lowercase hex"
  return bytes

namespace Json

def field (value : Value) (name : String) : Option Value :=
  match value with
  | .object members => (members.find? (·.1 == name)).map (·.2)
  | _ => none

def text : Value → Option String
  | .string value => some value
  | _ => none

def nat : Value → Option Nat
  | .number spelling => spelling.toNat?
  | _ => none

def items : Value → Option (Array Value)
  | .array values => some values
  | _ => none

def parse (input what : String) : Run Value :=
  match Verifier.StrictJson.parse input with
  | .ok value => pure value
  | .error _ => throw s!"{what} is not strict JSON"

def str (value : Value) (name : String) : Run String :=
  need ((field value name).bind text) s!"missing text member {name}"

/-- An optional text member. One of another type is refused, never read as absent. -/
def optStr (value : Value) (name : String) : Run (Option String) :=
  (field value name).mapM fun item => need (text item) s!"{name} must be text"

def num (value : Value) (name : String) : Run Nat :=
  need ((field value name).bind nat) s!"missing number member {name}"

def list (value : Value) (name : String) : Run (List Value) :=
  return (← need ((field value name).bind items) s!"missing array member {name}").toList

def strings (value : Value) (name : String) : Run (List String) := do
  (← list value name).mapM fun item => need (text item) s!"{name} holds a non-text item"

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def quote (value : String) : String :=
  let escape := fun (c : Char) =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c.toNat < 32 then "\\u00" ++ String.ofList [hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
    else c.toString
  "\"" ++ String.join (value.toList.map escape) ++ "\""

def array (items : List String) : String := "[" ++ ", ".intercalate items ++ "]"

/-- An object of already encoded member values on one line. -/
def row (members : List (String × String)) : String :=
  "{" ++ ", ".intercalate (members.map fun (name, value) => s!"{quote name}: {value}") ++ "}"

/-- An object of already encoded member values, one per line. -/
def object (members : List (String × String)) (indent := "") : String :=
  "{\n" ++ ",\n".intercalate (members.map fun (name, value) => s!"{indent}  {quote name}: {value}") ++
    s!"\n{indent}}"

end Json

end Operator
