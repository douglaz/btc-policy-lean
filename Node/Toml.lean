namespace Node.Toml

inductive Value where
  | text (value : String)
  | number (value : Int)
  | array (values : List Value)
  | boolean (value : Bool)

mutual
/-- Written out, because the kernel does not unfold the equality that Lean derives for a nested type. -/
def Value.same : Value → Value → Bool
  | .text a, .text b => a == b
  | .number a, .number b => a == b
  | .array a, .array b => Value.sameAll a b
  | .boolean a, .boolean b => a == b
  | _, _ => false

def Value.sameAll : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Value.sameAll as bs
  | _, _ => false
end

instance : BEq Value := ⟨Value.same⟩

abbrev Table := List (String × Value)

structure Document where
  top : Table := []
  chainBackend : Option Table := none
  pinBudget : Option Table := none
  channel : Option Table := none
  escapeOperator : Option Table := none
  readAuth : Option Table := none
  nodes : List Table := []
  /-- The `[[pin_slots]]` tables in file order. -/
  pinSlots : List Table := []
  deriving BEq

inductive Error where
  | syntax | duplicate | unknownTable

private inductive Section where
  | top | chainBackend | pinBudget | channel | escapeOperator | readAuth | node | pinSlot

private def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

private def keyChar (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == '-'

private def skipLine (input : List Char) : List Char := input.dropWhile (· != '\n')

private def skip (input : List Char) (comment := false) : List Char :=
  match input with
  | c :: rest =>
    if c == '\n' then skip rest false
    else if comment || c == '#' then skip rest true
    else if horizontal c || c == '\r' then skip rest false else input
  | [] => []

private def escape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | 'b' => some '\x08'
  | 't' => some '\t'
  | 'n' => some '\n'
  | 'f' => some '\x0c'
  | 'r' => some '\r'
  | _ => none

private def quoted (quote : Char) (chars : List Char) : List Char → Option (String × List Char)
  | [] => none
  | c :: rest =>
    if c == quote then some (String.ofList chars.reverse, rest)
    else if c == '\\' && quote == '"' then
      match rest with
      | e :: rest => do quoted quote ((← escape e) :: chars) rest
      | [] => none
    else if c < ' ' && c != '\t' || c == '\x7f' then none
    else quoted quote (c :: chars) rest

private def decimal (chars : List Char) : Option Int := do
  let negative := chars.head? == some '-'
  let chars := if negative || chars.head? == some '+' then chars.drop 1 else chars
  let parts := (String.ofList chars).splitOn "_"
  guard (parts.all fun part => !part.isEmpty && part.toList.all Char.isDigit)
  let digits := String.join parts
  guard (digits.length == 1 || digits.toList.head? != some '0')
  let n ← digits.toNat?
  return if negative then -Int.ofNat n else Int.ofNat n

private def atom (input : List Char) : Option (Value × List Char) := do
  match input with
  | c :: rest =>
    if c == '"' || c == '\'' then
      let (value, tail) ← quoted c [] rest
      return (.text value, tail)
    else
      let valid := fun c : Char => keyChar c || c == '+'
      let token := input.takeWhile valid
      let tail := input.dropWhile valid
      match String.ofList token with
      | "true" => return (.boolean true, tail)
      | "false" => return (.boolean false, tail)
      | _ => return (.number (← decimal token), tail)
  | [] => none

private def array : Nat → List Char → List Value → Option (Value × List Char)
  | 0, _, _ => none
  | fuel + 1, input, values => do
    match skip input with
    | ']' :: tail => return (.array values.reverse, tail)
    | input =>
      let (value, tail) ← atom input
      match skip tail with
      | ']' :: tail => return (.array (value :: values).reverse, tail)
      | ',' :: tail => array fuel tail (value :: values)
      | _ => none

private def atLineEnd (input : List Char) : Option (List Char) :=
  match input.dropWhile horizontal with
  | [] => some []
  | '#' :: tail => some ((skipLine tail).drop 1)
  | '\n' :: tail | '\r' :: '\n' :: tail => some tail
  | _ => none

private def assignment (input : List Char) : Option (String × Value × List Char) := do
  let key := input.takeWhile keyChar
  guard (!key.isEmpty)
  let '=' :: tail := (input.dropWhile keyChar).dropWhile horizontal | none
  let (value, tail) ← match tail.dropWhile horizontal with
    | '[' :: tail => array (tail.length + 1) tail []
    | tail => atom tail
  return (String.ofList key, value, ← atLineEnd tail)

private def add (table : Table) (key : String) (value : Value) : Except Error Table :=
  if table.any (·.1 == key) then .error .duplicate else .ok ((key, value) :: table)

private def put (doc : Document) (scope : Section) (key : String) (value : Value) :
    Except Error Document := do
  match scope with
  | .top => return { doc with top := ← add doc.top key value }
  | .chainBackend => return { doc with chainBackend := some (← add (doc.chainBackend.getD []) key value) }
  | .pinBudget => return { doc with pinBudget := some (← add (doc.pinBudget.getD []) key value) }
  | .channel => return { doc with channel := some (← add (doc.channel.getD []) key value) }
  | .escapeOperator =>
    return { doc with escapeOperator := some (← add (doc.escapeOperator.getD []) key value) }
  | .readAuth => return { doc with readAuth := some (← add (doc.readAuth.getD []) key value) }
  | .node =>
    let current :: earlier := doc.nodes | throw .syntax
    return { doc with nodes := (← add current key value) :: earlier }
  | .pinSlot =>
    let current :: earlier := doc.pinSlots | throw .syntax
    return { doc with pinSlots := (← add current key value) :: earlier }

private def header (doc : Document) (name : String) : Except Error (Document × Section) := do
  match name with
  | "chain_backend" =>
    if doc.chainBackend.isSome then throw .duplicate
    return ({ doc with chainBackend := some [] }, .chainBackend)
  | "pin_attempt_budget" =>
    if doc.pinBudget.isSome then throw .duplicate
    return ({ doc with pinBudget := some [] }, .pinBudget)
  | "channel" =>
    if doc.channel.isSome then throw .duplicate
    return ({ doc with channel := some [] }, .channel)
  | "escape_operator" =>
    if doc.escapeOperator.isSome then throw .duplicate
    return ({ doc with escapeOperator := some [] }, .escapeOperator)
  | "read_auth" =>
    if doc.readAuth.isSome then throw .duplicate
    return ({ doc with readAuth := some [] }, .readAuth)
  | _ => throw .unknownTable

private def read : Nat → List Char → Document → Section → Except Error Document
  | 0, _, _, _ => .error .syntax
  | fuel + 1, input, doc, scope => do
    match skip input with
    | [] => return { doc with nodes := doc.nodes.reverse, pinSlots := doc.pinSlots.reverse }
    | '[' :: tail =>
      let line := String.ofList (tail.takeWhile fun c => c != '#' && c != '\n' && c != '\r')
      let line := line.trimAsciiEnd.toString
      unless line.toList.getLast? == some ']' do throw .syntax
      let interior := (line.dropEnd 1).toString
      let (doc, scope) ← match interior.toList with
        | '[' :: name =>
          unless name.getLast? == some ']' do throw .syntax
          match ((String.ofList name.dropLast).splitOn ".").map (·.trimAscii.toString) with
          | ["channel", "nodes"] => pure ({ doc with nodes := [] :: doc.nodes }, .node)
          | ["pin_slots"] => pure ({ doc with pinSlots := [] :: doc.pinSlots }, .pinSlot)
          | _ => throw .unknownTable
        | _ => header doc interior.trimAscii.toString
      read fuel (skipLine tail) doc scope
    | input =>
      let some (key, value, tail) := assignment input | throw .syntax
      read fuel tail (← put doc scope key value) scope

/-- The configuration's TOML subset, with single-line strings, decimal numbers and flat arrays. -/
def parse (bytes : ByteArray) : Except Error Document := do
  let some text := String.fromUTF8? bytes | throw .syntax
  let chars := text.toList
  read (chars.length + 1) chars {} .top

/-- Each credential a configuration can hold, by key, and what a template shows in its place. -/
def placeholders : List (String × String) :=
  [("auth", "REPLACE-ON-THE-GUARDIAN:base64-of-rpcuser:rpcpassword"),
   ("bearer_hex", "REPLACE-ON-THE-GUARDIAN:64-hex-read-credential"),
   ("credential_hex", "REPLACE-ON-THE-GUARDIAN:64-hex-shared-with-the-escape-wallet")]

/-- `MAN-30`: every credential a template names still shows its placeholder. -/
def Document.isPublic (doc : Document) : Bool :=
  let tables := doc.top :: ([doc.chainBackend, doc.readAuth, doc.escapeOperator, doc.pinBudget,
    doc.channel].filterMap id ++ doc.nodes)
  tables.all fun table => table.all fun (name, value) =>
    match placeholders.lookup name, value with
    | none, _ => true
    | some placeholder, .text actual => actual == placeholder
    | some _, _ => false

/-- A document without what may differ between the template that a guardian endorsed and the configuration
    that it starts on (`MAN-36`): the value of each credential and the endorsements. The order of the keys
    in a table says nothing. -/
def Document.publicForm (doc : Document) : Document :=
  let clear := fun (table : Table) =>
    (table.filter (·.1 != "channel_endorsement")).map (fun (name, value) =>
      (name, if (placeholders.lookup name).isSome then .boolean true else value))
      |>.mergeSort (fun a b => a.1 ≤ b.1)
  { top := clear doc.top, chainBackend := doc.chainBackend.map clear, pinBudget := doc.pinBudget.map clear
    channel := doc.channel.map clear, escapeOperator := doc.escapeOperator.map clear
    readAuth := doc.readAuth.map clear, nodes := doc.nodes.map clear, pinSlots := doc.pinSlots.map clear }

end Node.Toml
