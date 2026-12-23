import Verifier.Bytes
import Std.Data.TreeSet

namespace Verifier.StrictJson

inductive Error where
  | syntax
  | trailingData
  | depth
  | duplicateMember
  | fraction
  | exponent
  | negativeZero
  | unsafeInteger
  deriving Repr

inductive Value where
  | null
  | bool (value : Bool)
  | number (spelling : String)
  | string (value : String)
  | array (values : Array Value)
  | object (members : Array (String × Value))

private structure Cursor where
  input : String
  pos : input.Pos

private abbrev Parser := StateT Cursor (Except Error)

private def fail (reason : Error := .syntax) : Parser α :=
  fun _ => .error reason

private def peek : Parser (Option Char) := do
  let cursor ← get
  return cursor.pos.get?

private def next : Parser Char := do
  let cursor ← get
  if h : cursor.pos ≠ cursor.input.endPos then
    set { cursor with pos := cursor.pos.next h }
    return cursor.pos.get h
  else fail

private def take (expected : Char) : Parser Bool := do
  if (← peek) == some expected then
    let _ ← next
    return true
  return false

private def expect (expected : Char) : Parser Unit := do
  unless ← take expected do fail

private def whitespace : Parser Unit := do
  let cursor ← get
  let mut pos := cursor.pos
  repeat
    let some c := pos.get? | break
    unless c == ' ' || c == '\t' || c == '\r' || c == '\n' do break
    if h : pos ≠ cursor.input.endPos then pos := pos.next h else break
  set { cursor with pos }

private def hexQuad : Parser Nat := do
  let mut spelling := ""
  for _ in [:4] do
    spelling := spelling.push (← next)
  let some bytes := hexDecode spelling | fail
  if h : 1 < bytes.size then
    return bytes[0].toNat * 256 + bytes[1].toNat
  else fail

private def unicodeEscape (decodeScalars : Bool) : Parser Char := do
  let high ← hexQuad
  -- The envelope recognizes an ASCII member name. A surrogate escape cannot be part of it.
  unless decodeScalars do
    return if 0xd800 ≤ high && high ≤ 0xdfff then Char.ofNat 0xfffd else Char.ofNat high
  if 0xd800 ≤ high && high ≤ 0xdbff then
    expect '\\'
    expect 'u'
    let low ← hexQuad
    unless 0xdc00 ≤ low && low ≤ 0xdfff do fail
    return Char.ofNat (0x10000 + (high - 0xd800) * 1024 + (low - 0xdc00))
  if 0xdc00 ≤ high && high ≤ 0xdfff then fail
  return Char.ofNat high

private def quoted (keep decodeScalars : Bool) : Parser String := do
  expect '"'
  let mut decoded := ""
  repeat
    let c ← next
    if c == '"' then break
    let scalar ← if c == '\\' then
      match ← next with
      | '"' => pure '"'
      | '\\' => pure '\\'
      | '/' => pure '/'
      | 'b' => pure (Char.ofNat 8)
      | 'f' => pure (Char.ofNat 12)
      | 'n' => pure '\n'
      | 'r' => pure '\r'
      | 't' => pure '\t'
      | 'u' => unicodeEscape decodeScalars
      | _ => fail
    else if c.toNat < 32 then fail else pure c
    if keep then decoded := decoded.push scalar
  return decoded

private def digits (initial : String) : Parser String := do
  let mut result := initial
  while (← peek).any Char.isDigit do
    result := result.push (← next)
  return result

private def requiredDigits (initial : String) : Parser String := do
  unless (← peek).any Char.isDigit do fail
  digits initial

/-- Recognize the JSON grammar separately from the verifier's exact-integer profile. -/
private def number : Parser String := do
  let negative ← take '-'
  let start := if negative then "-" else ""
  let whole ← if (← take '0') then
    if (← peek).any Char.isDigit then fail else pure (start.push '0')
  else requiredDigits start
  let result ← if (← take '.') then requiredDigits (whole.push '.') else pure whole
  if (← peek).any (fun c => c == 'e' || c == 'E') then
    let exponent := result.push (← next)
    let signed ← if (← peek).any (fun c => c == '+' || c == '-') then
      pure (exponent.push (← next))
    else pure exponent
    return ← requiredDigits signed
  return result

/-- `WIR-1`: the largest integer a JSON artifact or a sealed value may hold, 2^53 - 1. -/
def maxInteger : Nat := 9007199254740991

def integer (spelling : String) (limit := maxInteger) : Except Error Int := do
  if spelling.contains '.' then throw .fraction
  if spelling.contains 'e' || spelling.contains 'E' then throw .exponent
  if spelling == "-0" then throw .negativeZero
  let digits := (toString limit).length
  if spelling.length > digits + (spelling.toList.head? == some '-').toNat then throw .unsafeInteger
  let some value := spelling.toInt? | throw .syntax
  if value.natAbs > limit then throw .unsafeInteger
  return value

private def literal (spelling : String) : Parser Unit := do
  for c in spelling do expect c

private inductive Mode where
  | full
  | cold
  | request
  | envelope
  | skip
  | revision
  deriving BEq

private def value : Nat → Mode → Parser Value
  | 0, _ => fail .depth
  | fuel + 1, mode => do
    whitespace
    let keep := mode == .full || mode == .cold || mode == .request
    match ← peek with
    | some '"' => return .string (← quoted keep keep)
    | some 'n' => literal "null"; return .null
    | some 't' => literal "true"; return .bool true
    | some 'f' => literal "false"; return .bool false
    | some '[' =>
      expect '['
      whitespace
      let mut items := #[]
      unless ← take ']' do
        repeat
          let item ← value fuel (if keep then mode else .skip)
          if keep then items := items.push item
          whitespace
          if ← take ']' then break
          expect ','
      return .array items
    | some '{' =>
      expect '{'
      whitespace
      let mut members := #[]
      let mut names : Std.TreeSet String := {}
      unless ← take '}' do
        repeat
          whitespace
          let name ← quoted (keep || mode == .envelope) keep
          whitespace
          expect ':'
          let isRevision := mode == .envelope && name == "protocol_version"
          let item ← value fuel (if keep then mode else if isRevision then .revision else .skip)
          if keep || isRevision then
            if names.contains name then fail .duplicateMember
            names := names.insert name
            members := members.push (name, item)
          whitespace
          if ← take '}' then break
          expect ','
      return .object members
    | some c =>
      unless c == '-' || c.isDigit do fail
      let spelling ← number
      if mode == .full || mode == .cold then
        match integer spelling (if mode == .cold then 2^64 - 1 else maxInteger) with
        | .ok _ => pure ()
        | .error reason => fail reason
      return .number spelling
    | none => fail

private def document (mode : Mode) (input : String) : Except Error Value :=
  (do
    let parsed ← value 65 mode
    whitespace
    if (← peek).isSome then fail .trailingData
    return parsed : Parser Value).run' { input, pos := input.startPos }

def parse (input : String) : Except Error Value := document .full input

/-- The artifact profile cold Recovery keeps: any unsigned 64-bit integer, as sets sealed before
    `WIR-1`'s bound may hold. -/
def parseCold (input : String) : Except Error Value := document .cold input

/-- The request schema has no numeric fields. Preserve valid JSON numbers for type checking. -/
def parseRequest (input : String) : Except Error Value := document .request input

/-- Scan the document's syntax, retaining only the top-level revision member. -/
def envelope (input : String) : Except Error Value := document .envelope input

end Verifier.StrictJson
