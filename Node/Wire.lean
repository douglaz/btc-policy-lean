import Init.Data.String.Decode
import Node.Framing
import Std.Data.TreeSet

namespace Node.Wire

open Node.Secret (buffer put byteAt)

inductive BodyError where
  | tooLarge | unreadable | malformed
  deriving DecidableEq

def BodyError.status : BodyError → Nat
  | .tooLarge => 413
  | _ => 400

def maxBodyBytes : Nat := 1048576

private structure Span where
  start : Nat := 0
  stop : Nat := 0
  size : Nat := 0

private abbrev Parser := ReaderT ByteArray (StateT Nat (Except BodyError))

private def malformed : Parser α := fun _ _ => .error .malformed

private def peek : Parser UInt8 := do
  return byteAt (← read) (← get)

private def next : Parser UInt8 := do
  let pos ← get
  let bytes ← read
  if h : pos < bytes.size then
    set (pos + 1)
    return bytes[pos]
  else malformed

private def take (token : UInt8) : Parser Bool := do
  if (← peek) != token then return false
  modify (· + 1)
  return true

private def expect (token : UInt8) : Parser Unit := do
  unless ← take token do malformed

def whitespaceByte (byte : UInt8) : Bool :=
  byte == 32 || (9 ≤ byte && byte ≤ 13)

private def whitespace : Parser Unit := do
  let bytes ← read
  let mut pos ← get
  while #[9, 10, 13, 32].contains (byteAt bytes pos) do
    pos := pos + 1
  set pos

private def hexQuad : Parser Nat := do
  let mut scalar := 0
  for _ in [:4] do
    let b := (← next).toNat
    let nibble ←
      if 48 ≤ b && b ≤ 57 then pure (b - 48)
      else if 65 ≤ b && b ≤ 70 then pure (b - 55)
      else if 97 ≤ b && b ≤ 102 then pure (b - 87)
      else malformed
    scalar := scalar * 16 + nibble
  return scalar

private def quotedChar : Parser Char := do
  let pos ← get
  let first ← next
  if first == 92 then
    match ← next with
    | 34 => return '"'
    | 47 => return '/'
    | 92 => return Char.ofNat 92
    | 98 => return Char.ofNat 8
    | 102 => return Char.ofNat 12
    | 110 => return Char.ofNat 10
    | 114 => return Char.ofNat 13
    | 116 => return Char.ofNat 9
    | 117 =>
      let high ← hexQuad
      if 0xd800 ≤ high && high ≤ 0xdbff then
        expect 92
        expect 117
        let low ← hexQuad
        unless 0xdc00 ≤ low && low ≤ 0xdfff do malformed
        return Char.ofNat (0x10000 + (high - 0xd800) * 1024 + low - 0xdc00)
      if 0xdc00 ≤ high && high ≤ 0xdfff then malformed
      return Char.ofNat high
    | _ => malformed
  else if first < 32 then malformed
  else if first < 128 then return Char.ofNat first.toNat
  else
    let some scalar := (← read).utf8DecodeChar? pos | malformed
    set (pos + scalar.utf8Size)
    return scalar

private def quoted : Parser Span := do
  expect 34
  let start ← get
  let mut size := 0
  while (← peek) != 34 do
    size := size + (← quotedChar).utf8Size
  let stop ← get
  expect 34
  return ⟨start, stop, size⟩

private def equalsName (bytes : @& ByteArray) (span : Span) (name : String) : Bool := Id.run do
  let expected := name.toUTF8
  if span.size != expected.size then return false
  let mut pos := span.start
  for i in [:expected.size] do
    let .ok (scalar, endPos) := (quotedChar bytes).run pos | return false
    if scalar.toNat != (byteAt expected i).toNat then return false
    pos := endPos
  return pos == span.stop

private def compareNames (bytes : @& ByteArray) (left right : Span) : Ordering := Id.run do
  if left.size != right.size then return compare left.size right.size
  let mut a := left.start
  let mut b := right.start
  while a < left.stop && b < right.stop do
    let .ok (x, nextA) := (quotedChar bytes).run a | return .lt
    let .ok (y, nextB) := (quotedChar bytes).run b | return .gt
    if x != y then return compare x.toNat y.toNat
    a := nextA
    b := nextB
  return .eq

private def uint (bound : Nat) : Parser Nat := do
  let first ← next
  if first < 48 || first > 57 then malformed
  if first == 48 then return 0
  let mut total := first.toNat - 48
  while 48 ≤ (← peek) && (← peek) ≤ 57 do
    total := total * 10 + (← next).toNat - 48
    if total ≥ bound then malformed
  return total

private def skipValue : Nat → Parser Unit
  | 0 => malformed
  | fuel + 1 => do
    let first ← peek
    match first with
    | 34 => discard quoted
    | 110 => for token in #[110, 117, 108, 108] do expect token
    | 116 => for token in #[116, 114, 117, 101] do expect token
    | 102 => for token in #[102, 97, 108, 115, 101] do expect token
    | 91 =>
      expect 91
      whitespace
      unless ← take 93 do
        repeat
          skipValue fuel
          whitespace
          if ← take 93 then break
          expect 44
          whitespace
    | 123 =>
      let bytes ← read
      expect 123
      whitespace
      let mut names : Std.TreeSet Span (compareNames bytes) := {}
      unless ← take 125 do
        repeat
          let name ← quoted
          if names.contains name then malformed
          names := names.insert name
          whitespace
          expect 58
          whitespace
          skipValue fuel
          whitespace
          if ← take 125 then break
          expect 44
          whitespace
    | _ =>
      let negative ← take 45
      let amount ← uint (2 ^ 53)
      if negative && amount == 0 then malformed

private def quotedArray : Parser (Array Span) := do
  expect 91
  whitespace
  let mut entries := #[]
  unless ← take 93 do
    repeat
      entries := entries.push (← quoted)
      whitespace
      if ← take 93 then break
      expect 44
      whitespace
  return entries

inductive Kind where
  | spend | refresh | clawback
  deriving DecidableEq

def Kind.label : Kind → String
  | .spend => "spend"
  | .refresh => "refresh"
  | .clawback => "clawback"

def Kind.tag : Kind → UInt8
  | .spend => 1
  | .refresh => 2
  | .clawback => 3

private structure Layout where
  kind : Kind
  primary : Option Span := none
  escape : Option Span := none
  rungs : Array Span := #[]
  pin : Span := {}
  nonce : Span := {}
  signature : Span := {}
  expiry : Nat := 0
  policyVersion : Nat := 0

private def layout (revisionFive := false) : Parser Layout := do
  let bytes ← read
  whitespace
  expect 123
  whitespace
  let tagged ← quoted
  let some kind := ([Kind.spend, .refresh, .clawback].find? fun kind =>
    equalsName bytes tagged kind.label) | malformed
  if revisionFive && kind == .clawback then malformed
  let names := #[kind.label, "nonce", "expiry", "policy_version", "coord_sig"] ++
    (if kind == .spend then #["escape", "escape_bumps", "pin"] else #[])
  whitespace
  expect 58
  whitespace
  expect 123
  whitespace
  let mut result : Layout := { kind }
  let mut seen : Std.TreeSet Span (compareNames bytes) := {}
  repeat
    let key ← quoted
    if seen.contains key then malformed
    seen := seen.insert key
    whitespace
    expect 58
    whitespace
    match names.findIdx? (equalsName bytes key) with
    | some 0 => result := { result with primary := some (← quoted) }
    | some 1 => result := { result with nonce := ← quoted }
    | some 2 => result := { result with expiry := ← uint (if revisionFive then 2 ^ 64 else 2 ^ 53) }
    | some 3 => result := { result with policyVersion := ← uint (2 ^ 32) }
    | some 4 => result := { result with signature := ← quoted }
    | some 5 => result := { result with escape := some (← quoted) }
    | some 6 => if revisionFive then malformed else result := { result with rungs := ← quotedArray }
    | some _ => result := { result with pin := ← quoted }
    | none => if revisionFive then malformed else skipValue 63
    whitespace
    if ← take 125 then break
    expect 44
    whitespace
  whitespace
  expect 125
  whitespace
  unless (← get) == bytes.size && result.primary.isSome &&
      (kind != .spend || result.escape.isSome) do malformed
  return result

/-- The authenticated channel already bounds the padded request by its envelope limit. -/
def taggedRequest (bytes : ByteArray) : Bool :=
  (((layout false) bytes).run' 0).isOk

private def writeChar (out : ByteArray) (offset : Nat) (scalar : Char) : ByteArray :=
  let n := scalar.toNat
  let trail := fun shift => UInt8.ofNat (128 + ((n >>> shift) &&& 63))
  if n < 128 then put out offset (UInt8.ofNat n)
  else if n < 2048 then
    put (put out offset (UInt8.ofNat (192 + (n >>> 6)))) (offset + 1) (trail 0)
  else if n < 65536 then
    let out := put out offset (UInt8.ofNat (224 + (n >>> 12)))
    let out := put out (offset + 1) (trail 6)
    put out (offset + 2) (trail 0)
  else
    let out := put out offset (UInt8.ofNat (240 + (n >>> 18)))
    let out := put out (offset + 1) (trail 12)
    let out := put out (offset + 2) (trail 6)
    put out (offset + 3) (trail 0)

private def materialize (body : @& ByteArray) (span : Span) : ByteArray := Id.run do
  if span.stop - span.start == span.size then return body.extract span.start span.stop
  let mut out := buffer span.size
  let mut pos := span.start
  let mut offset := 0
  while pos < span.stop do
    -- Only validated spans enter this pass.
    let .ok (scalar, nextPos) := (quotedChar body).run pos | break
    out := writeChar out offset scalar
    offset := offset + scalar.utf8Size
    pos := nextPos
  return out

inductive FieldKind where
  | string (maxBytes : Nat)
  | uint (exclusiveMax : Nat)

inductive Field where
  | string (start stop size : Nat)
  | uint (value : Nat)

def Field.bytes (body : @& ByteArray) : Field → ByteArray
  | .string start stop size => materialize body ⟨start, stop, size⟩
  | .uint _ => .empty

def Field.matches (body : @& ByteArray) (text : String) : Field → Bool
  | .string start stop size => equalsName body ⟨start, stop, size⟩ text
  | .uint _ => false

private def Field.width : Field → Nat
  | .string _ _ size => size
  | .uint _ => 0

/-- Read an exact schema without turning an opaque string field into a Lean String. -/
def fields (body : ByteArray) (schema : List (String × FieldKind))
    (padding : Option (Nat × Option Nat) := none) :
    Except BodyError (Array Field) := do
  let space := if padding.isSome then pure () else whitespace
  let parse : Parser (Array Field) := do
    space
    expect 123
    space
    let mut values : Array (Option Field) := Array.replicate schema.length none
    let slots := schema.zipIdx
    for i in [:schema.length] do
      if i != 0 then
        expect 44
        space
      let name ← quoted
      let some ((_, kind), slot) := slots.find? (fun ((key, _), _) =>
        equalsName body name key) | malformed
      if padding.isSome && (slot != i || name.stop - name.start != name.size) then malformed
      let current := values
      if h : slot < current.size then
        unless current[slot].isNone do malformed
        space
        expect 58
        space
        let value ← match kind with
          | .string bound => do
            let span ← quoted
            if span.size > bound || (padding.isSome && span.stop - span.start != span.size) then malformed
            else pure (.string span.start span.stop span.size)
          | .uint bound => Field.uint <$> uint bound
        values := current.set slot (some value) h
      else malformed
      space
    expect 125
    if let some (overhead, payloadSlot) := padding then
      let width := (payloadSlot.bind (fun i => values[i]?.join)).map Field.width |>.getD 0
      unless body.size == overhead + width do malformed
      for _ in [(← get):body.size] do expect 32
    else
      whitespace
    unless (← get) == body.size do malformed
    return values.filterMap id
  return (← (parse body).run 0).1

structure Body where
  kind : Kind
  primary : ByteArray
  escape : ByteArray
  rungs : Array ByteArray
  pin : ByteArray
  nonce : ByteArray
  signature : ByteArray
  expiry : Nat
  policyVersion : Nat
  padded : ByteArray := .empty
  revision : Nat := 4

def Body.wipe (body : Body) : BaseIO Unit := do
  Secret.wipe body.primary
  Secret.wipe body.escape
  for rung in body.rungs do Secret.wipe rung
  Secret.wipe body.pin
  Secret.wipe body.nonce
  Secret.wipe body.signature
  Secret.wipe body.padded

private def paddedBody (bytes : @& ByteArray) (shape : Layout) : ByteArray := Id.run do
  let fields := [shape.pin, shape.nonce, shape.signature]
  let cleared := bytes.size - (fields.map (fun span => span.stop - span.start)).sum
  let allowance := if shape.kind == .spend then 6 * (64 + 64) + 144 else 6 * 64 + 144
  let size := cleared + allowance
  if bytes.size > size then return .empty
  let mut padded := ByteArray.emptyWithCapacity size
  for _ in [:size] do padded := padded.push 32
  return bytes.copySlice 0 padded 0 bytes.size

private def decode (bytes : ByteArray) (keepRelay : Bool) : Except BodyError Body := do
  let parsed ← ((layout false) bytes).run' 0
  let copy := materialize bytes
  return ⟨parsed.kind, copy (parsed.primary.getD {}), copy (parsed.escape.getD {}),
    parsed.rungs.map copy, copy parsed.pin, copy parsed.nonce, copy parsed.signature,
    parsed.expiry, parsed.policyVersion, if keepRelay then paddedBody bytes parsed else .empty, 4⟩

/-- The envelope already bounds this payload. Keep its original padding when relaying it again. -/
def decodeRelay (bytes : ByteArray) : Except BodyError Body :=
  (decode bytes false).map fun body => { body with padded := bytes }

def Body.revisionFive (body : Body) : Framing.Request :=
  { primary := body.primary
    escape := if body.kind == .spend then some body.escape else none
    pin := body.pin
    nonce := body.nonce
    signature := body.signature
    expiry := body.expiry
    policyVersion := body.policyVersion }

private def sextet (byte : UInt8) : Option Nat :=
  if 65 ≤ byte && byte ≤ 90 then some (byte - 65).toNat
  else if 97 ≤ byte && byte ≤ 122 then some (byte - 71).toNat
  else if 48 ≤ byte && byte ≤ 57 then some (byte + 4).toNat
  else if byte == 43 then some 62
  else if byte == 47 then some 63
  else none

private def canonicalBase64Span (bytes : @& ByteArray) (start stop size : Nat) : Bool := Id.run do
  if stop - start != size || size % 4 != 0 then return false
  if size == 0 then return true
  let pad := if byteAt bytes (stop - 1) != 61 then 0
    else if byteAt bytes (stop - 2) != 61 then 1 else 2
  for offset in [start:stop - pad] do
    if (sextet (byteAt bytes offset)).isNone then return false
  let last := (sextet (byteAt bytes (stop - pad - 1))).getD 0
  return (pad != 1 || last % 4 == 0) && (pad != 2 || last % 16 == 0)

def canonicalBase64 (bytes : @& ByteArray) : Bool :=
  canonicalBase64Span bytes 0 bytes.size bytes.size

private def decodeRevisionFive (bytes : ByteArray) (bound : Option Nat) : Except BodyError Body := do
  if let some max := bound then
    unless bytes.size ≤ Framing.maxPayload max do throw .tooLarge
  let parsed ← ((layout true) bytes).run' 0
  let primary := parsed.primary.getD {}
  let escape := parsed.escape.getD {}
  unless canonicalBase64Span bytes primary.start primary.stop primary.size &&
      canonicalBase64Span bytes escape.start escape.stop escape.size do throw .malformed
  unless parsed.pin.size ≤ 64 && parsed.nonce.size ≤ 64 && parsed.signature.size ≤ 144 do throw .malformed
  let copy := materialize bytes
  return ⟨parsed.kind, copy primary, copy escape, #[], copy parsed.pin, copy parsed.nonce,
    copy parsed.signature, parsed.expiry, parsed.policyVersion, .empty, 5⟩

/-- Parse before allocating the canonical Relay. Its fit check belongs to admission gate 9. -/
def withRevisionFive (bytes : ByteArray) (use : Body → IO α) : IO (Except BodyError α) :=
  Secret.withBytes bytes fun bytes => do
    if bytes.size > maxBodyBytes then return .error .tooLarge
    match decodeRevisionFive bytes none with
    | .error error => return .error error
    | .ok body =>
      try return .ok (← use body)
      finally body.wipe

/-- Receive validates exact canonical bytes and padding in the authenticated inner payload. -/
def withRevisionFiveRelay (bytes : ByteArray) (bound : Nat) (use : Body → IO α) : IO (Except BodyError α) :=
  Secret.withBytes bytes fun bytes => do
    match decodeRevisionFive bytes (some bound) with
    | .error error => return .error error
    | .ok body =>
      try
        let req := body.revisionFive
        unless ← Framing.isCanonical (req.parts false) req.padLength bytes do return .error .malformed
        return .ok (← use body)
      finally body.wipe

/-- The reader transfers a final-capacity allocation to the decoder.
    A successful caller owns the parsed fields and must wipe them. -/
def readBody (size : Nat) (receive : USize → IO ByteArray) (keepRelay := false)
    (revision := 4) : IO (Except BodyError Body) := do
  if size > maxBodyBytes then return .error .tooLarge
  let some bytes ← (try some <$> receive size.toUSize catch _ => pure none)
    | return .error .unreadable
  Secret.withBytes bytes fun body => pure do
    if body.size != size then throw .unreadable
    if revision == 5 then decodeRevisionFive body none else decode body keepRelay

def withBody (size : Nat) (receive : USize → IO ByteArray) (use : Body → IO α) :
    IO (Except BodyError α) := do
  match ← readBody size receive with
  | .error reason => return .error reason
  | .ok body =>
    try return .ok (← use body)
    finally body.wipe

end Node.Wire
