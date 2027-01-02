import Node.Secret
import Verifier.SocketAddress
import Std.Internal.UV.TCP
import Std.Internal.UV.Timer

namespace Node.Http

open Std.Internal.UV

inductive Failure where
  | address | transport | timeout | framing | redirect | oversized | malformed
  /-- HTTP 503: the backend can serve no call at the moment. -/
  | unavailable
  /-- The credential file gave no credential, for this reason. Nothing was sent. -/
  | credential (reason : Nat)
  | rpc (code : Int)
  | chain | downloading | index | relay | stale | internal | cancelled
  deriving BEq, Repr

abbrev Call := ExceptT Failure IO

abbrev Write := IO.Promise (Except IO.Error Unit)

/-- Runs after the connection is established. It may start the write (by
    running its argument) only while the caller's authority still holds, and
    returns `none` to refuse it. Nothing reaches the socket before it runs. -/
abbrev WriteFence := IO (Option Write) → IO (Option Write)

def WriteFence.allow : WriteFence := id

/-- A native connection. An outbound one is opened by a poison guard, in plaintext to a
    loopback port or over TLS 1.3 to a routable endpoint. A plaintext link's first write, and a
    TLS link's first packet, enters the guard's descriptor table before the last poison read
    and stays there until the link closes. Poison aborts every descriptor in the table,
    discarding what the kernel has not sent, so no byte leaves after poison returns. An
    inbound one is a connection the TLS listener accepted. -/
opaque Link : Type := Unit

/-- This node's TLS key and certificate under the routable form, with the sealed keys a
    peer's certificate can be bound to. -/
opaque Tls : Type := Unit

opaque Listener : Type := Unit

/-- What the far end of a link proves in its handshake, before a request byte is written:
    nothing on plaintext loopback, a certificate bound to the sealed channel key at one
    manifest position, or a certificate carrying one exact TLS key. -/
inductive Proof where
  | plain
  | backend
  | member (index : Nat)
  | key (tlsKey : ByteArray)

structure Dial where
  host : String
  port : UInt16
  proof : Proof

/-- Opens a link. The milliseconds bound the handshake and the whole exchange. -/
abbrev Linker := Dial → UInt64 → BaseIO (Option Link)

@[extern "btc_policy_node_link_begin"]
private opaque Link.begin (link : @& Link) (header payload : @& ByteArray)
    (nextMs : UInt64) : BaseIO Bool := pure false

@[extern "btc_policy_node_link_finish"]
private opaque Link.finish (link : @& Link) : BaseIO Bool := pure false

/-- `none` is a deadline or a failed connection. An empty array is the end of the stream. -/
@[extern "btc_policy_node_link_recv"]
opaque Link.recv (link : @& Link) (count : UInt32) : BaseIO (Option ByteArray) := pure none

@[extern "btc_policy_node_link_close"]
opaque Link.close (link : @& Link) : BaseIO Unit := pure ()

/-- Fails unless every key has its length. The members' keys are concatenated in node order.
    The certificate is bound to `sealed`: a member's channel key, or with `coordinatorBound`
    the coordinator auth key. -/
@[extern "btc_policy_node_tls_create"]
opaque Tls.create (sealed : @& Secret.Key) (manifest coordinator members : @& ByteArray)
    (coordinatorBound : Bool := false) : BaseIO (Option Tls) := pure none

/-- An identity bound to no sealed key: a peer knows it by its TLS key alone, or not at all.
    A 32-byte seed fixes that key, an empty one draws a fresh key. -/
@[extern "btc_policy_node_tls_unbound"]
opaque Tls.unbound (seed manifest coordinator members : @& ByteArray) : BaseIO (Option Tls) := pure none

/-- Present a proof provided by the caller, keeping the same peer verification profile. -/
@[extern "btc_policy_node_tls_with_proof"]
opaque Tls.withProof (seed der : @& ByteArray) (profile : @& Tls) : BaseIO (Option Tls) := pure none

@[extern "btc_policy_node_link_presented"]
opaque Link.presented (link : @& Link) : BaseIO ByteArray := pure .empty

@[extern "btc_policy_node_listener_pending"]
opaque Listener.pending (listener : @& Listener) (millis : UInt32) : BaseIO Bool := pure false

@[extern "btc_policy_node_link_arm_from_arrival"]
opaque Link.armFromArrival (link : @& Link) (millis : UInt64) : BaseIO Bool := pure false

@[extern "btc_policy_node_link_deadline_passed"]
opaque Link.deadlinePassed (link : @& Link) : BaseIO Bool := pure false

/-- Read straight into the locked buffer. In header mode stop at the blank line and
    shorten the view to the bytes read. Complete is 1, incomplete or overlong is 2. -/
@[extern "btc_policy_node_link_fill_locked"]
opaque Link.fillLocked (link : @& Link) (buffer : @& Secret.Locked) (head := false) : BaseIO UInt8 := pure 0

/-- The TLS public key of a 32-byte seed, as a configuration pins it. -/
@[extern "btc_policy_node_tls_public"]
opaque Tls.seedPublic (seed : @& ByteArray) : BaseIO (Option ByteArray) := pure none

/-- What a handshake would prove of a DER certificate: 0 unusable, 1 bound to no sealed key,
    2 the coordinator auth key, 4 plus its position a member's channel key. -/
@[extern "btc_policy_node_tls_classify"]
opaque Tls.classify (tls : @& Tls) (der : @& ByteArray) : BaseIO UInt32 := pure 0

@[extern "btc_policy_node_tls_listen"]
opaque Listener.bind (host : @& String) (port : UInt16) (backlog : UInt32) : BaseIO (Option Listener) :=
  pure none

/-- Blocks for the next connection. `none` is a failed accept. -/
@[extern "btc_policy_node_tls_accept"]
opaque Listener.accept (listener : @& Listener) : BaseIO (Option Link) := pure none

/-- The local address an accepted connection arrived at, as the kernel prints it: `a.b.c.d`
    or a bracketed IPv6 address, then the port. Empty when it cannot be read. -/
@[extern "btc_policy_node_link_local"]
opaque Link.localAddress (link : @& Link) : BaseIO String := pure ""

/-- The addresses a host stands for, as text, in resolver order. Resolution finds a route
    and proves nothing: the handshake alone names the far end. -/
@[extern "btc_policy_node_resolve"]
opaque resolveHost (host : @& String) : BaseIO (Array String) := pure #[]

/-- The address an accepted connection came from, as the accept gave it. Empty when it has none. -/
@[extern "btc_policy_node_link_source"]
opaque Link.source (link : @& Link) : BaseIO String := pure ""

private def literalOf (text : String) : Option String := do
  let (host, digits) ← if text.toList.head? == some '[' then
      match (text.drop 1).toString.splitOn "]:" with
      | [host, digits] => some (host, digits)
      | _ => none
    else match text.splitOn ":" with
      | [host, digits] => some (host, digits)
      | _ => none
  Verifier.SocketAddress.literal host (← digits.toNat?)

/-- The canonical endpoint an accepted connection arrived at. An IPv4 connection to a
    dual-stack listener arrives at its IPv4 address. -/
def Link.arrivedAt (link : @& Link) : BaseIO (Option String) :=
  return literalOf (← link.localAddress)

/-- Every address a connection to one of this node's pinned endpoints can arrive at, each
    with the endpoint as the manifest writes it. A literal stands for itself, an IPv4-mapped
    one for its IPv4 address. A host name stands for the addresses it resolves to now, once.
    The error is the first endpoint that resolves to nothing. On a tie the first pinned
    endpoint is the one served. -/
def arrivalPins (pinned : List String) : BaseIO (Except String (List (String × String))) := do
  let mut pins := []
  for endpoint in pinned do
    let some parsed := Verifier.SocketAddress.parse endpoint | return .error endpoint
    if parsed.kind != .name then
      pins := pins ++ [((Verifier.SocketAddress.literal parsed.host parsed.port).getD endpoint, endpoint)]
      continue
    let found := (← resolveHost parsed.host).toList.filterMap (Verifier.SocketAddress.literal · parsed.port)
    if found.isEmpty then return .error endpoint
    pins := pins ++ found.map (·, endpoint)
  return .ok pins

/-- One deadline for what follows on an accepted connection. -/
@[extern "btc_policy_node_link_arm"]
opaque Link.arm (link : @& Link) (millis : UInt64) : BaseIO Bool := pure false

/-- The listener's handshake, with `Tls.classify`'s code for the caller's certificate. A
    caller with no certificate is bound to no sealed key. Zero is a failed handshake. -/
@[extern "btc_policy_node_link_admit"]
opaque Link.admit (tls : @& Tls) (link : @& Link) : BaseIO UInt32 := pure 0

/-- Writes one response on an accepted connection and ends its stream. -/
@[extern "btc_policy_node_link_reply"]
opaque Link.reply (link : @& Link) (header body : @& ByteArray) : BaseIO Bool := pure false

/-- Writes one response on an accepted connection and keeps its stream open. -/
@[extern "btc_policy_node_link_answer"]
opaque Link.answer (link : @& Link) (header body : @& ByteArray) : BaseIO Bool := pure false

private def loopbackPort (endpoint : String) : Except Failure UInt16 := do
  let ["127.0.0.1", digits] := endpoint.splitOn ":" | throw .address
  unless digits.utf8ByteSize ≤ 5 && digits.toList.all Char.isDigit do throw .address
  let some port := digits.toNat? | throw .address
  unless port > 0 && port ≤ 65535 do throw .address
  return port.toUInt16

def loopback (endpoint : String) : Except Failure Std.Net.SocketAddress := do
  return .v4 ⟨.ofParts 127 0 0 1, ← loopbackPort endpoint⟩

/-- A plaintext dial reaches `127.0.0.1` only, and a proving dial a routable host only: an
    IP literal, or a host name the native dial resolves for routing. -/
def Dial.to (endpoint : String) (proof : Proof := .plain) : Except Failure Dial := do
  if let .plain := proof then return ⟨"127.0.0.1", ← loopbackPort endpoint, .plain⟩
  let some parsed := Verifier.SocketAddress.parse endpoint | throw .address
  match proof with
  | .backend => unless parsed.kind != .name do throw .address
  | .key _ => unless parsed.form.isSome do throw .address
  | _ => unless parsed.form == some .routable do throw .address
  return ⟨parsed.host, parsed.port.toUInt16, proof⟩

def connectLink (link : Linker) (endpoint : String) (millis : Nat) (proof : Proof := .plain) :
    BaseIO (Option Link) :=
  match Dial.to endpoint proof with
  | .ok dial => link dial (min millis (UInt64.size - 1)).toUInt64
  | .error _ => pure none

def headerLimit := 8192

/-- One timer spans connect, send, headers and body, including a trickling peer. -/
private def timed (alarm : IO.Promise Unit) (op : IO.Promise (Except IO.Error α)) : Call α := do
  let some (.ok x) ← IO.waitAny [op.result?, alarm.result?.map (fun _ => none) (sync := true)]
    | if ← IO.hasFinished alarm.result? then throw .timeout else throw .transport
  return x

private def lineEnd (bytes : @& ByteArray) (start : Nat) : Option Nat := Id.run do
  for index in [start:bytes.size - 1] do
    if Secret.byteAt bytes index == 13 && Secret.byteAt bytes (index + 1) == 10 then
      return some index
  return none

private def asciiLower (byte : UInt8) : UInt8 :=
  if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

/-- RFC 9110 5.6.2: a byte of a field name. -/
private def tokenByte (byte : UInt8) : Bool :=
  let lower := asciiLower byte
  (97 ≤ lower && lower ≤ 122) || (48 ≤ byte && byte ≤ 57) || "!#$%&'*+-.^_`|~".toUTF8.data.contains byte

private def matchesAscii (bytes : @& ByteArray) (start : Nat) (text : @& ByteArray)
    (foldCase := false) : Bool := Id.run do
  for i in [:text.size] do
    let byte := Secret.byteAt bytes (start + i)
    if (if foldCase then asciiLower byte else byte) != Secret.byteAt text i then return false
  return true

private def decimal (bytes : @& ByteArray) (start stop maxDigits : Nat) : Option Nat := Id.run do
  if stop ≤ start || maxDigits < stop - start then return none
  let mut value := 0
  for index in [start:stop] do
    let byte := Secret.byteAt bytes index
    if byte < 48 || 57 < byte then return none
    value := 10 * value + byte.toNat - 48
  return some value

private def responseHead (bytes : @& ByteArray) (limit : Nat) (onlyOk : Bool) : Except Failure (Nat × Nat) := do
  let protocol := "HTTP/1.1 ".toUTF8
  let some first := lineEnd bytes 0 | throw .framing
  unless matchesAscii bytes 0 protocol &&
      (first == 12 || (first > 12 && Secret.byteAt bytes 12 == 32)) do throw .framing
  let some status := decimal bytes protocol.size 12 3 | throw .framing
  if 300 ≤ status && status < 400 then throw .redirect
  if onlyOk && status == 503 then throw .unavailable
  if onlyOk && status != 200 then throw .framing
  let mut index := first + 2
  let mut length := none
  while index + 2 < bytes.size do
    let some stop := lineEnd bytes index | throw .framing
    let mut colon := index
    while colon < stop && Secret.byteAt bytes colon != 58 do
      let byte := asciiLower (Secret.byteAt bytes colon)
      unless (97 ≤ byte && byte ≤ 122) || (48 ≤ byte && byte ≤ 57) || byte == 45 do throw .framing
      colon := colon + 1
    unless index < colon && colon < stop do throw .framing
    let nameIs := fun (name : ByteArray) => name.size == colon - index && matchesAscii bytes index name true
    if nameIs "transfer-encoding".toUTF8 then throw .framing
    if nameIs "content-length".toUTF8 then
      if length.isSome then throw .framing
      let space := fun i => let b := Secret.byteAt bytes i; b == 32 || b == 9
      let mut start := colon + 1
      let mut finish := stop
      while start < finish && space start do start := start + 1
      while start < finish && space (finish - 1) do finish := finish - 1
      let some size := decimal bytes start finish 12 | throw .framing
      if size > limit then throw .oversized
      length := some size
    index := stop + 2
  let some size := length | throw .framing
  return (status, size)

/-- A request head reduced to literals and numbers. No field holds request bytes. -/
structure Request where
  method : String
  path : String
  since : Nat
  length : Nat
  /-- Exactly one `Authorization` header, and it carries the read credential. -/
  credential : Bool := false
  hasLength : Bool := false
  jsonType : Bool := false
  validLength : Bool := true
  http11 : Bool := true

private def saturating (bytes : @& ByteArray) (start stop bound : Nat) : Option Nat := Id.run do
  if stop ≤ start then return none
  let mut value := 0
  for index in [start:stop] do
    let byte := Secret.byteAt bytes index
    if byte < 48 || 57 < byte then return none
    value := min bound (10 * value + byte.toNat - 48)
  return some value

private def literal (bytes : @& ByteArray) (start stop : Nat) (text : String) : Bool :=
  text.utf8ByteSize == stop - start && matchesAscii bytes start text.toUTF8

private def prefixed (bytes : @& ByteArray) (start stop : Nat) (text : String) : Bool :=
  text.utf8ByteSize ≤ stop - start && matchesAscii bytes start text.toUTF8

/-- Unknown targets map to `/`, which no route serves. Only `/events?since=` followed
    by digits below 2^64 sets a cursor. -/
private def target (bytes : @& ByteArray) (start stop : Nat) : String × Nat :=
  match ["/sign", "/channel", "/events", "/healthz", "/pending",
    "/setup/pair", "/setup/endorse", "/setup/prepare", "/setup/start"].find? (literal bytes start stop) with
  | some path => (path, 0)
  | none =>
    if !prefixed bytes start stop "/events?" then ("/", 0)
    else if !prefixed bytes start stop "/events?since=" then ("/events", 0)
    else match saturating bytes (start + 14) stop UInt64.size with
      | some value => ("/events", if value < UInt64.size then value else 0)
      | none => ("/events", 0)

private def requestTarget (bytes : @& ByteArray) (first : Nat) : Option (String × String × Nat × Bool) := do
  let mut spaces := []
  for index in [:first] do
    if Secret.byteAt bytes index == 32 then spaces := index :: spaces
  let [second, space] := spaces | none
  unless 0 < space && Secret.byteAt bytes (space + 1) == 47 do none
  let http11 := literal bytes (second + 1) first "HTTP/1.1"
  unless http11 || literal bytes (second + 1) first "HTTP/1.0" do none
  let method := if literal bytes 0 space "GET" then "GET"
    else if literal bytes 0 space "POST" then "POST" else "OTHER"
  let (path, since) := target bytes (space + 1) second
  return (method, path, since, http11)

def requestLine (bytes : @& ByteArray) : Option (String × String) := do
  unless bytes.size ≥ 2 && bytes.validateUTF8 do none
  let (method, path, _, _) ← requestTarget bytes (bytes.size - 2)
  return (method, path)

/-- Reads every byte of the credential whatever the first difference is. -/
private def sameSlice (bytes : @& ByteArray) (start stop : Nat) (text : @& ByteArray) : Bool := Id.run do
  if text.isEmpty || stop - start != text.size then return false
  let mut seen : UInt8 := 0
  for i in [:text.size] do
    seen := seen ||| (Secret.byteAt bytes (start + i) ^^^ Secret.byteAt text i)
  return seen == 0

/-- Parse a request head without copying bytes into a string. A field line without a token
    directly before its colon, or with a bare line feed (RFC 9112 5), Transfer-Encoding and
    duplicate Content-Length are refused. The length saturates at `limit + 1`. `credential`
    is the exact `Authorization` value that authenticates a read; empty matches nothing. -/
def request (bytes : @& ByteArray) (limit : Nat) (credential : @& ByteArray := .empty)
    (setup := false) : Option Request := do
  unless bytes.size ≥ 4 && bytes.validateUTF8 do none
  let stop := bytes.size - 4
  let lineStop := fun index => min stop ((lineEnd bytes index).getD stop)
  let first := lineStop 0
  let (method, path, since, http11) ← requestTarget bytes first
  let mut length := none
  let mut lengthCount := 0
  let mut validLength := true
  let mut typeCount := 0
  let mut jsonType := false
  let mut offered := 0
  let mut matched := false
  let mut index := first + 2
  while index ≤ stop do
    let finish := lineStop index
    let mut colon := index
    while colon < finish && tokenByte (Secret.byteAt bytes colon) do colon := colon + 1
    unless index < colon && colon < finish && Secret.byteAt bytes colon == 58 do none
    for offset in [colon + 1:finish] do
      let byte := Secret.byteAt bytes offset
      if byte == 10 then none
    let nameIs := fun (name : String) => name.utf8ByteSize == colon - index &&
      matchesAscii bytes index name.toUTF8 true
    let blank := fun i => let b := Secret.byteAt bytes i; b == 32 || b == 9 || (!setup && b == 13)
    let mut start := colon + 1
    let mut end_ := finish
    while start < end_ && blank start do start := start + 1
    while start < end_ && blank (end_ - 1) do end_ := end_ - 1
    if setup then
      for offset in [start:end_] do
        let byte := Secret.byteAt bytes offset
        if byte < 32 || byte == 127 then none
    if nameIs "transfer-encoding" then none
    if nameIs "content-length" then
      lengthCount := lengthCount + 1
      length := saturating bytes start end_ (limit + 1)
      validLength := lengthCount == 1 && length.isSome
      unless setup || validLength do none
    if nameIs "content-type" then
      typeCount := typeCount + 1
      jsonType := literal bytes start end_ "application/json"
    if nameIs "authorization" then
      offered := offered + 1
      matched := sameSlice bytes start end_ credential
    index := finish + 2
  return ⟨method, path, since, length.getD 0, offered == 1 && matched,
    lengthCount == 1, typeCount == 1 && jsonType, validLength, http11⟩

def assemble (chunks : List ByteArray) (start size : Nat) : ByteArray := Id.run do
  let mut result := Secret.buffer size
  let mut skip := start
  let mut written := 0
  for chunk in chunks do
    if written == size then break
    let count := min (chunk.size - skip) (size - written)
    result := chunk.copySlice skip result written count
    written := written + count
    skip := skip - chunk.size
  return result

/-- A JSON reply of public data with its long strings cut while it is read. A string nested deeper
    than `cutDepth` keeps its first `cutLength` bytes, and a limit counts what is kept. -/
structure Cut where
  kept : ByteArray := .empty
  depth : UInt32 := 0
  /-- Zero outside a string, else one more than the bytes kept of the open one. -/
  open_ : UInt32 := 0
  escaped : Bool := false

/-- The members of one transaction, in the `tx` of a block's reply in a batch, are this deep. -/
def cutDepth : UInt32 := 5

/-- More than a vault script or a hash needs in hex. -/
def cutLength : UInt32 := 128

private def Cut.go (chunk : @& ByteArray) (index : Nat) (kept : ByteArray) (depth open_ : UInt32)
    (escaped : Bool) : Cut :=
  if h : index < chunk.size then
    let byte := chunk[index]
    if open_ == 0 then
      let depth := if byte == 91 || byte == 123 then depth + 1
        else if byte == 93 || byte == 125 then depth - 1 else depth
      go chunk (index + 1) (kept.push byte) depth (if byte == 34 then 1 else 0) false
    else if byte == 34 && !escaped then go chunk (index + 1) (kept.push byte) depth 0 false
    else
      let escaped := byte == 92 && !escaped
      if cutDepth < depth && cutLength < open_ then go chunk (index + 1) kept depth open_ escaped
      else go chunk (index + 1) (kept.push byte) depth (open_ + 1) escaped
  else ⟨kept, depth, open_, escaped⟩

def Cut.feed (cut : Cut) (chunk : ByteArray) : Cut :=
  let ⟨kept, depth, open_, escaped⟩ := cut
  go chunk 0 kept depth open_ escaped

/-- A channel peer can echo the request in any response field. Gather owned
    chunks and parse headers and body from scoped, final-size arrays. A reply is complete with the bytes
    that its head declares. With `toEnd` it is complete only once the far end has closed the stream right
    after them. With `beyond`, bytes after them are not part of it and are dropped (`OPR-50`). -/
private def receiveResponse (read : Nat → Call ByteArray) (limit : Nat) (onlyOk : Bool)
    (consume : Nat → ByteArray → IO α) (cut := false) (toEnd := false) (beyond := false) : Call α := do
  let chunks ← IO.mkRef ([] : List ByteArray)
  let next : Nat → Call ByteArray := fun count => do
    let chunk ← read count
    -- The stream ended before the complete reply: the connection is lost.
    if chunk.isEmpty then throw .transport
    chunks.modify (chunk :: ·)
    return chunk
  try
    let mut count := 0
    let mut endOfHead := 0
    let mut tail : UInt32 := 0
    while endOfHead == 0 && count < headerLimit do
      let chunk ← next (headerLimit - count)
      let mut offset := 0
      for byte in chunk do
        offset := offset + 1
        tail := (tail <<< 8) ||| byte.toUInt32
        if tail == 0x0d0a0d0a then
          endOfHead := count + offset
          break
      count := count + chunk.size
    if endOfHead == 0 then throw .oversized
    let head ← pure (assemble (← chunks.get).reverse 0 endOfHead)
    -- A cut reply may state any length: only what is kept of it takes memory.
    let (status, size) ← try liftExcept (responseHead head (if cut then 10 ^ 12 else limit) onlyOk)
      finally Secret.wipe head
    let total := endOfHead + size
    if total < count && !beyond then throw .framing
    if cut then
      let mut body := ({} : Cut).feed (assemble (← chunks.get).reverse endOfHead (min count total - endOfHead))
      while count < total do
        let chunk ← read (min 65536 (total - count))
        if chunk.isEmpty then throw .transport
        body := body.feed chunk
        if limit < body.kept.size then throw .oversized
        count := count + chunk.size
      return ← consume status body.kept
    while count < total do
      let chunk ← next (min 65536 (total - count))
      count := count + chunk.size
    if toEnd then unless (← read 1).isEmpty do throw .framing
    consume status (assemble (← chunks.get).reverse endOfHead size)
  finally
    for chunk in ← chunks.get do Secret.wipe chunk

def receive (read : Nat → Call ByteArray) (limit : Nat) (cut := false) (toEnd := false) (beyond := false) : Call ByteArray :=
  receiveResponse read limit true (fun _ body => pure body) cut toEnd beyond

/-- If the send races the timeout, the runtime still owns its write buffers until
    the completion callback. The payload gets a separate allocation with the same lifetime. The header
    may hold a credential, and the caller gives it up. -/
private def sendPayload (socket : TCP.Socket) (header payload : ByteArray) (alarm : IO.Promise Unit)
    (fence : WriteFence) : IO (Option Write) := do
  let own := payload.copySlice 0 (Secret.buffer payload.size) 0 payload.size
  let clear : BaseIO Unit := do
    Secret.wipe own
    Secret.wipe header
  try
    let started ← fence do
      if ← IO.hasFinished alarm.result? then return none
      some <$> socket.send #[header, own]
    match started with
    | none =>
      clear
      return none
    | some sent =>
      let _ ← BaseIO.mapTask (fun _ => clear) sent.result? (sync := true)
      return some sent
  catch e =>
    clear
    throw e

/-- An empty chunk is the end of the stream. -/
private def readChunk (socket : TCP.Socket) (alarm : IO.Promise Unit) (size : Nat) :
    Call ByteArray := do
  let op ← socket.recv? size.toUInt64
  let result ← try timed alarm op catch failure =>
    socket.cancelRecv
    if let some (.ok (some bytes)) ← IO.wait op.result? then Secret.wipe bytes
    throw failure
  return result.getD .empty

/-- The fence starts the write under its locks. The rest of it completes after they are released. -/
private def linkedExchange (link : Link) (header payload : ByteArray) (fence : WriteFence)
    (receive : (Nat → Call ByteArray) → Call α) (nextMs : UInt64 := 0) : Call α := do
  let failed ← IO.mkRef false
  let started ← fence do
    unless ← link.begin header payload nextMs do
      failed.set true
      return none
    some <$> IO.Promise.new
  let some write := started | throw (if ← failed.get then .transport else .cancelled)
  let sent ← link.finish
  write.resolve (if sent then .ok () else .error (.userError "link write failed"))
  unless sent do throw .transport
  receive fun count => do
    let some bytes ← link.recv count.toUInt32 | throw .transport
    return bytes

/-- `auth` is base64 text, or empty for none. It is copied into the one array of the head alone. -/
private def postHead (endpoint path : String) (auth : ByteArray) (size : Nat) (keepAlive : Bool := false) : ByteArray :=
  let credentials := if auth.isEmpty then [] else ["Authorization: Basic ".toUTF8, auth, "\r\n".toUTF8]
  let connection := if keepAlive then "keep-alive" else "close"
  Secret.joined ([s!"POST {path} HTTP/1.1\r\nHost: {endpoint}\r\n".toUTF8] ++ credentials ++
    [s!"Content-Type: application/json\r\nContent-Length: {size}\r\nConnection: {connection}\r\n\r\n".toUTF8])

/-- The head of one exchange. The credential is asked for here and wiped once it is in the head. -/
private def headOf (endpoint path : String) (credential : Call ByteArray) (size : Nat) : Call ByteArray := do
  let visible := fun (byte : UInt8) => 33 ≤ byte && byte ≤ 126
  unless path.toList.head? == some '/' && !Secret.anyByte path.toUTF8 (!visible ·) do throw .framing
  let head ← liftM <| Secret.withBytes (← credential) fun auth =>
    pure (if Secret.anyByte auth (!visible ·) then none else some (postHead endpoint path auth size))
  let some head := head | throw .framing
  return head

/-- One plaintext exchange on a new loopback socket. The alarm ends it at any point. The head is made
    once the connection stands. -/
private def loopbackExchange (port : UInt16) (head : Call ByteArray) (payload : ByteArray) (alarm : IO.Promise Unit)
    (receive : (Nat → Call ByteArray) → Call α) (fence : WriteFence) : Call α := do
  let socket ← TCP.Socket.new
  try
    timed alarm (← socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩))
    let header ← head
    let some sent ← sendPayload socket header payload alarm fence
      | if ← IO.hasFinished alarm.result? then throw .timeout else throw .cancelled
    timed alarm sent
    receive (readChunk socket alarm)
  finally socket.cancelRecv

private def exchange (endpoint path : String) (credential : Call ByteArray) (payload : ByteArray) (millis : Nat)
    (receive : (Nat → Call ByteArray) → Call α) (fence : WriteFence) (link : Option Linker := none)
    (proof : Proof := .plain) : Call α := do
  let dial ← liftExcept (Dial.to endpoint proof)
  let head := headOf endpoint path credential payload.size
  ExceptT.mk do
    try
      if let some linker := link then
        let some link ← linker dial (min millis (UInt64.size - 1)).toUInt64 | return .error .transport
        try
          return ← (do
            let header ← head
            try linkedExchange link header payload fence receive
            finally Secret.wipe header).run
        finally link.close
      -- TLS runs only on a guard's link.
      let .plain := dial.proof | return .error .transport
      let timer ← Timer.mk millis.toUInt64 false
      let alarm ← timer.next
      try (loopbackExchange dial.port head payload alarm receive fence).run
      finally timer.stop
    catch _ => return .error .transport

def postChannel (endpoint : String) (payload : ByteArray) (limit millis : Nat)
    (consume : Nat → ByteArray → IO α) (fence : WriteFence) (link : Option Linker := none)
    (proof : Proof := .plain) : Call α :=
  exchange endpoint "/channel" (pure .empty) payload millis
    (fun read => receiveResponse read limit false (fun status body => Secret.withBytes body (consume status)))
    fence link proof

/-- The session keeps its guarded connection open for the fenced Escape export. -/
def postOperator (link : Link) (endpoint : String) (payload : ByteArray) (limit : Nat)
    (consume : Nat → ByteArray → IO α) (fence : WriteFence) (exportMs : UInt64 := 0) : Call α :=
  let session := exportMs == 0
  let header := postHead endpoint (if session then "/session" else "/export") .empty payload.size session
  linkedExchange link header payload fence
    (fun read => receiveResponse read limit false (fun status body => Secret.withBytes body (consume status)))
    exportMs

/-- One request with a caller-built head on a link the caller opened, with any reply status. -/
def roundTrip (link : Link) (head payload : ByteArray) (limit : Nat) (toEnd := false)
    (fence := WriteFence.allow) : Call (Nat × ByteArray) :=
  linkedExchange link head payload fence
    (fun read => receiveResponse read limit false (fun status body => pure (status, body)) (toEnd := toEnd))

def post (endpoint path auth : String) (payload : ByteArray) (limit millis : Nat) (fence : WriteFence)
    (link : Option Linker := none) (cut := false) : Call ByteArray :=
  exchange endpoint path (pure auth.toUTF8) payload millis (receive · limit cut) fence link

/-- The guardian's numeric Bitcoin Core address and a credential copied for this exchange. -/
def postBackend (endpoint path : String) (credential : Call ByteArray) (payload : ByteArray)
    (limit millis : Nat) (fence : WriteFence) (link : Linker) (cut := false) : Call ByteArray :=
  exchange endpoint path credential payload millis (receive · limit cut) fence (some link) .backend

/-- `OPR-17`: `post` on this machine with a credential that is asked for in each exchange. -/
def postWith (endpoint path : String) (credential : Call ByteArray) (payload : ByteArray) (limit millis : Nat)
    (fence : WriteFence) (cut := false) : Call ByteArray :=
  exchange endpoint path credential payload millis (receive · limit cut (beyond := true)) fence

/-- One exchange with no deadline, for `WTC-4`'s long operations alone. It ends with the complete
    reply, a transport failure, or when its supervisor resolves `closed`. -/
def postLong (endpoint path : String) (credential : Call ByteArray) (payload : ByteArray) (limit : Nat) (closed : IO.Promise Unit)
    (beyond := false) : Call ByteArray := do
  let port ← liftExcept (loopbackPort endpoint)
  ExceptT.mk do
    try (loopbackExchange port (headOf endpoint path credential payload.size) payload closed
      (receive · limit (beyond := beyond)) .allow).run
    catch _ => return .error .transport

end Node.Http
