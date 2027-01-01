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
      let digits : Parser Unit := do
        unless 48 ≤ (← peek) && (← peek) ≤ 57 do malformed
        while 48 ≤ (← peek) && (← peek) ≤ 57 do discard next
      discard <| take 45
      if (← peek) == 48 then discard next else digits
      if ← take 46 then digits
      if (← take 101) || (← take 69) then
        unless ← take 43 do discard <| take 45
        digits

inductive Kind where
  | spend | refresh
  deriving DecidableEq

def Kind.label : Kind → String
  | .spend => "spend"
  | .refresh => "refresh"

def Kind.tag : Kind → UInt8
  | .spend => 1
  | .refresh => 2

private structure Layout where
  kind : Kind
  primary : Option Span := none
  escape : Option Span := none
  pin : Span := {}
  nonce : Span := {}
  signature : Span := {}
  expiry : Nat := 0
  policyVersion : Nat := 0

/-- A signing request's member spans. Every member is known: an unknown one is malformed. -/
private def layout : Parser Layout := do
  let bytes ← read
  whitespace
  expect 123
  whitespace
  let tagged ← quoted
  let some kind := ([Kind.spend, .refresh].find? fun kind => equalsName bytes tagged kind.label) | malformed
  let names := #[kind.label, "nonce", "expiry", "policy_version", "coord_sig"] ++
    (if kind == .spend then #["escape", "pin"] else #[])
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
    | some 2 => result := { result with expiry := ← uint (2 ^ 64) }
    | some 3 => result := { result with policyVersion := ← uint (2 ^ 32) }
    | some 4 => result := { result with signature := ← quoted }
    | some 5 => result := { result with escape := some (← quoted) }
    | some _ => result := { result with pin := ← quoted }
    | none => malformed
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
  | strings
  | boolean

inductive Field where
  | string (start stop size : Nat)
  | uint (value : Nat)
  | strings (spans : Array (Nat × Nat × Nat))
  | boolean (value : Bool)

def Field.bytes (body : @& ByteArray) : Field → ByteArray
  | .string start stop size => materialize body ⟨start, stop, size⟩
  | _ => .empty

def Field.matches (body : @& ByteArray) (text : String) : Field → Bool
  | .string start stop size => equalsName body ⟨start, stop, size⟩ text
  | _ => false

def Field.width : Field → Nat
  | .string _ _ size => size
  | _ => 0

/-- Decode a verified string span directly into a final-size locked buffer. -/
def Field.locked (body : @& ByteArray) : Field → BaseIO (Option Secret.Locked)
  | .string start stop size => do
    let some out ← Secret.Locked.allocate size.toUInt32 | return none
    if stop - start == size then
      out.copyFrom 0 body start.toUInt32 size.toUInt32
    else
      let mut pos := start
      let mut offset := 0
      while pos < stop do
        let .ok (scalar, next) := (quotedChar body).run pos | break
        let width := scalar.utf8Size
        let n := scalar.toNat
        let lead := if width == 1 then n else (if width == 2 then 192 else if width == 3 then 224 else 240) +
          (n >>> (6 * (width - 1)))
        out.put offset.toUInt32 lead.toUInt8
        for i in [1:width] do
          out.put (offset + i).toUInt32 (128 + ((n >>> (6 * (width - 1 - i))) &&& 63)).toUInt8
        offset := offset + width
        pos := next
    return some out
  | _ => pure none

def Field.texts (body : @& ByteArray) : Field → Option (List String)
  | .strings spans => spans.toList.mapM fun (start, stop, size) =>
    String.fromUTF8? (materialize body ⟨start, stop, size⟩)
  | _ => none

private def stringsField : Parser Field := do
  expect 91
  whitespace
  let mut spans := #[]
  unless ← take 93 do
    repeat
      let span ← quoted
      spans := spans.push (span.start, span.stop, span.size)
      whitespace
      if ← take 93 then break
      expect 44
      whitespace
  return .strings spans

/-- A value of its kind. A plain string holds no escape. -/
private def fieldValue (kind : FieldKind) (plain : Bool) : Parser Field := do
  match kind with
  | .string bound =>
    let span ← quoted
    if span.size > bound || (plain && span.stop - span.start != span.size) then malformed
    else pure (.string span.start span.stop span.size)
  | .uint bound => Field.uint <$> uint bound
  | .strings => stringsField
  | .boolean =>
    if ← take 116 then
      expect 114; expect 117; expect 101
      return .boolean true
    else
      expect 102; expect 97; expect 108; expect 115; expect 101
      return .boolean false

/-- The members `schema` names in a response object, each at most once. A member it does not
    name is skipped, whatever its value (`WIR-4`). -/
def replyFields (body : ByteArray) (schema : List (String × FieldKind)) :
    Except BodyError (Array (Option Field)) := do
  let parse : Parser (Array (Option Field)) := do
    whitespace
    expect 123
    whitespace
    let mut values : Array (Option Field) := Array.replicate schema.length none
    let slots := schema.zipIdx
    unless ← take 125 do
      repeat
        let name ← quoted
        whitespace
        expect 58
        whitespace
        match slots.find? (fun ((key, _), _) => equalsName body name key) with
        | some ((_, kind), slot) =>
          if (values[slot]?.join).isSome then malformed
          let value ← fieldValue kind false
          values := values.setIfInBounds slot (some value)
        | none => skipValue 63
        whitespace
        if ← take 125 then break
        expect 44
        whitespace
    whitespace
    unless (← get) == body.size do malformed
    return values
  return (← (parse body).run 0).1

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
        let value ← fieldValue kind padding.isSome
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

/-- Locate a top-level array of strings for removal before the public JSON parser runs. -/
def stringListField (body : ByteArray) (key : String) :
    Except BodyError (Array Field × Nat × Nat) := do
  let parse : Parser (Array Field × Nat × Nat) := do
    whitespace
    expect 123
    whitespace
    let mut result := none
    unless ← take 125 do
      repeat
        let name ← quoted
        whitespace
        expect 58
        whitespace
        if equalsName body name key then
          unless result.isNone do malformed
          let start ← get
          let .strings spans ← stringsField | malformed
          let stop ← get
          result := some (spans.map (fun (a, b, c) => .string a b c), start, stop)
        else skipValue 63
        whitespace
        if ← take 125 then break
        expect 44
        whitespace
    whitespace
    unless (← get) == body.size do malformed
    let some found := result | malformed
    return found
  return (← (parse body).run 0).1

structure Body where
  kind : Kind
  primary : ByteArray
  escape : ByteArray
  pin : ByteArray
  nonce : ByteArray
  signature : ByteArray
  expiry : Nat
  policyVersion : Nat

def Body.wipe (body : Body) : BaseIO Unit := do
  Secret.wipe body.primary
  Secret.wipe body.escape
  Secret.wipe body.pin
  Secret.wipe body.nonce
  Secret.wipe body.signature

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
  let parsed ← (layout bytes).run' 0
  let primary := parsed.primary.getD {}
  let escape := parsed.escape.getD {}
  unless canonicalBase64Span bytes primary.start primary.stop primary.size &&
      canonicalBase64Span bytes escape.start escape.stop escape.size do throw .malformed
  unless parsed.pin.size ≤ 64 && parsed.nonce.size ≤ 64 && parsed.signature.size ≤ 144 do throw .malformed
  let copy := materialize bytes
  return ⟨parsed.kind, copy primary, copy escape, copy parsed.pin, copy parsed.nonce,
    copy parsed.signature, parsed.expiry, parsed.policyVersion⟩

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
def readBody (size : Nat) (receive : USize → IO ByteArray) : IO (Except BodyError Body) := do
  if size > maxBodyBytes then return .error .tooLarge
  let some bytes ← (try some <$> receive size.toUSize catch _ => pure none)
    | return .error .unreadable
  Secret.withBytes bytes fun body => pure do
    if body.size != size then throw .unreadable
    decodeRevisionFive body none

def withBody (size : Nat) (receive : USize → IO ByteArray) (use : Body → IO α) :
    IO (Except BodyError α) := do
  match ← readBody size receive with
  | .error reason => return .error reason
  | .ok body =>
    try return .ok (← use body)
    finally body.wipe

end Node.Wire
