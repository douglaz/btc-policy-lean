namespace Verifier.SocketAddress

private def decimal (text : String) (limit : Nat) : Bool :=
  !text.isEmpty && (text.toList.head? != some '0' || text == "0") &&
    text.length ≤ (toString limit).length && text.toList.all Char.isDigit &&
    (text.toNat?).any (· ≤ limit)

private def octets (text : String) : Option (List Nat) :=
  let parts := text.splitOn "."
  if parts.length == 4 && parts.all (decimal · 255) then some (parts.filterMap String.toNat?) else none

private def ipv4 (text : String) : Bool := (octets text).isSome

private def hexDigit (c : Char) : Option Nat :=
  let lower := c.toLower
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ lower && lower ≤ 'f' then some (lower.toNat - 87) else none

private def hexGroup (text : String) : Option Nat :=
  if text.isEmpty || text.length > 4 then none
  else text.toList.foldlM (fun value c => (16 * value + ·) <$> hexDigit c) 0

private def groups (text : String) : List String :=
  if text.isEmpty then [] else text.splitOn ":"

/-- The 16-bit groups of one side of an address. A dotted quad in the last place is two. -/
private def groupValues (parts : List String) (allowIPv4 : Bool) : Option (List Nat) := do
  if allowIPv4 then
    if let some [a, b, c, d] := parts.getLast?.bind octets then
      return (← parts.dropLast.mapM hexGroup) ++ [256 * a + b, 256 * c + d]
  parts.mapM hexGroup

/-- The eight groups of an IPv6 address in any RFC 4291 text form, without a zone. -/
private def ipv6Groups (text : String) : Option (List Nat) :=
  match text.splitOn "::" with
  | [full] => (groupValues (groups full) true).filter (·.length == 8)
  | [left, right] => do
    let head ← groupValues (groups left) false
    let tail ← groupValues (groups right) true
    guard (head.length + tail.length < 8)
    return head ++ List.replicate (8 - head.length - tail.length) 0 ++ tail
  | _ => none

private def dotted (high low : Nat) : String :=
  s!"{high / 256}.{high % 256}.{low / 256}.{low % 256}"

/-- The first longest run of zero groups, as its start and length. -/
private def zeroRun (values : List Nat) : Nat × Nat := Id.run do
  let mut best := (0, 0)
  let mut start := 0
  let mut length := 0
  for (value, index) in values.zipIdx do
    if value == 0 then
      if length == 0 then start := index
      length := length + 1
      if length > best.2 then best := (start, length)
    else length := 0
  return best

/-- RFC 5952 text: lowercase, no leading zeros, the first longest run of two or more zero
    groups compressed, and an IPv4-mapped address with its dotted quad. -/
private def renderIPv6 (values : List Nat) : String :=
  let join := fun (part : List Nat) => ":".intercalate (part.map fun value => String.ofList (Nat.toDigits 16 value))
  match values with
  | [0, 0, 0, 0, 0, 0xffff, high, low] => "::ffff:" ++ dotted high low
  | _ =>
    let (start, length) := zeroRun values
    if length < 2 then join values
    else join (values.take start) ++ "::" ++ join (values.drop (start + length))

/-- Check textual socket syntax without resolving a name or opening a socket. -/
def valid (text : String) : Bool :=
  if text.toList.head? == some '[' then
    match (text.drop 1).toString.splitOn "]:" with
    | [address, port] => (ipv6Groups address).isSome && decimal port 65535
    | _ => false
  else
    match text.splitOn ":" with
    | [address, port] => ipv4 address && decimal port 65535
    | _ => false

private def label (text : String) : Bool :=
  let chars := text.toList
  !chars.isEmpty && chars.length ≤ 63 && chars.head? != some '-' && chars.getLast? != some '-' &&
    chars.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'z') || c == '-'

private def addressNumber (text : String) : Bool :=
  text.toList.all Char.isDigit ||
    match text.toList with
    | '0' :: 'x' :: first :: rest => (first :: rest).all (fun c => (hexDigit c).isSome)
    | _ => false

/-- A lowercase RFC 1123 host name with no trailing dot. Legacy IPv4 spellings with
    hexadecimal components also stay out of the host name form. -/
private def hostName (text : String) : Bool :=
  let labels := text.splitOn "."
  text.length ≤ 253 && labels.all label && !labels.getLast?.any (·.toList.all Char.isDigit) &&
    !labels.all addressNumber

inductive Kind where
  | v4 | v6 | name
  deriving BEq, Repr

/-- A canonical `host:port` split once. An IPv6 host is held without its brackets, as a
    resolver takes it. -/
structure Endpoint where
  host : String
  port : Nat
  kind : Kind
  deriving BEq, Repr

/-- The one text form of each endpoint: a dotted IPv4 literal, a bracketed RFC 5952 IPv6
    literal or a lowercase host name, then a nonzero decimal port. Anything that would render
    differently is refused. -/
def parse (text : String) : Option Endpoint := do
  let (host, digits, kind) ←
    if text.toList.head? == some '[' then
      match (text.drop 1).toString.splitOn "]:" with
      | [address, port] =>
        if (ipv6Groups address).map renderIPv6 == some address then some (address, port, Kind.v6) else none
      | _ => none
    else
      match text.splitOn ":" with
      | [address, port] =>
        if ipv4 address then some (address, port, Kind.v4)
        else if hostName address then some (address, port, Kind.name) else none
      | _ => none
  guard (decimal digits 65535 && digits != "0")
  return ⟨host, ← digits.toNat?, kind⟩

/-- Whether a parsed host is the IPv4 or the IPv6 wildcard address. -/
def Endpoint.wildcard (endpoint : Endpoint) : Bool :=
  endpoint.kind != .name && (endpoint.host == "0.0.0.0" || endpoint.host == "::")

/-- The endpoint a resolver's or the kernel's address text stands for, in the form `parse`
    takes. An IPv4-mapped IPv6 address is its IPv4 address. -/
def literal (host : String) (port : Nat) : Option String :=
  if ipv4 host then some s!"{host}:{port}" else
    (ipv6Groups host).map fun
      | [0, 0, 0, 0, 0, 0xffff, high, low] => s!"{dotted high low}:{port}"
      | values => s!"[{renderIPv6 values}]:{port}"

/-- The endpoint forms a manifest may pin: `127.0.0.1`, or a routable host. A routable host
    is an IP literal that is neither a loopback nor an unspecified address, or a host name
    other than `localhost` and the names under it. -/
inductive Form where
  | loopback | routable
  deriving BEq, Repr

def Endpoint.form (endpoint : Endpoint) : Option Form := do
  let host := endpoint.host
  match endpoint.kind with
  | .v4 =>
    if host == "127.0.0.1" then return .loopback
    guard ((host.splitOn ".").head? != some "127" && host != "0.0.0.0")
  | .v6 => guard (host != "::" && host != "::1" && host != "::ffff:0.0.0.0" &&
      (host.splitOn ".").head? != some "::ffff:127")
  | .name => guard ((host.splitOn ".").getLast? != some "localhost")
  return .routable

def form (text : String) : Option Form :=
  (parse text).bind Endpoint.form

/-- `MAN-45`: the address a `listen_addr` names for a listener on `port`: a wildcard or a
    routable IP literal, never a host name, with that port. -/
def bindable (text : String) (port : Nat) : Option Endpoint := do
  let bind ← parse text
  guard (bind.port == port && bind.kind != .name && (bind.wildcard || bind.form == some .routable))
  return bind

end Verifier.SocketAddress
