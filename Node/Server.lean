import Std.Sync.Mutex
import Node.Http
import Node.Share
import Node.Channel

namespace Node.Server

open Std.Internal.UV

private def maxConnections : Nat := 128
/-- `API-26`: how many of them the routable form keeps for the other members. -/
private def keptConnections : Nat := 32
private def requestHeaderLimit : Nat := 16 * 1024

private def await (promise : IO.Promise (Except IO.Error α)) : IO α := do
  match ← IO.wait promise.result? with
  | some (.ok value) => return value
  | some (.error e) => throw e
  | none => throw (IO.userError "socket operation ended")

def bind (endpoint : String) : IO TCP.Socket := do
  let addr ← match Http.loopback endpoint with
    | .ok addr => pure addr
    | .error _ => throw (IO.userError "listener endpoint must be nonzero loopback")
  let socket ← TCP.Socket.new
  socket.bind addr
  -- libuv can defer a bind error until the next socket operation.
  let .v4 actual ← socket.getSockName | throw (IO.userError "listener address differs")
  unless Std.Net.SocketAddress.v4 actual == addr do throw (IO.userError "listener address differs")
  socket.listen maxConnections.toUInt32
  return socket

/-- An accepted connection: a libuv socket of the loopback listener, or a native TLS link of
    the routable one. -/
inductive Stream where
  | plain (socket : TCP.Socket)
  | tls (link : Http.Link)

/-- A TLS link keeps its own deadline, five seconds here. A libuv socket is timed by an alarm. -/
private def Stream.arm : Stream → BaseIO Unit
  | .tls link => discard (link.arm 5000)
  | .plain _ => pure ()

private def recv (socket : Stream) (size : Nat)
    (alarm : Option (IO.Promise Unit) := none) : IO (Option ByteArray) := do
  let socket ← match socket with
    | .tls link => return ← link.recv size.toUInt32
    | .plain socket => pure socket
  let op ← socket.recv? size.toUInt64
  if let some timer := alarm then
    let expired ← IO.waitAny [op.result?.map (fun _ => false) (sync := true),
      timer.result?.map Option.isSome (sync := true)]
    if expired then
      socket.cancelRecv
      if let some (.ok (some bytes)) ← IO.wait op.result? then Secret.wipe bytes
      return none
  let bytes ← await op
  if let some timer := alarm then
    if ← IO.hasFinished timer.result? then
      if let some chunk := bytes then Secret.wipe chunk
      return none
  return some (bytes.getD .empty)

structure Frame where
  request : Http.Request
  tail : ByteArray
  start : Nat

/-- The request head within five seconds of the connection's arrival. A plaintext connection starts them
    here, as soon as it is taken. A TLS link had its deadline set when it arrived, and its handshake has
    used a part. Malformed framing can put PIN-bearing body bytes before the blank line. Each
    receive allocation stays owned until it is wiped. The head is copied once into
    a final-size array, parsed and wiped. The frame owns the last receive allocation,
    which can hold body bytes. -/
def readFrame (socket : Stream) (limit : Nat) (caller : Routes.Caller)
    (credential : ByteArray) (setup := false) : IO (Except Routes.Reply Frame) := do
  let chunks ← IO.mkRef ([] : List ByteArray)
  let timer ← Timer.mk 5000 false
  try
    let alarm ← timer.next
    let mut count := 0
    let mut tail : UInt32 := 0
    let mut resolved := false
    while count < requestHeaderLimit do
      let countLimit := if setup then 1 else 4096
      let some chunk ← recv socket (min countLimit (requestHeaderLimit - count)) (some alarm)
        | return .error (.error 408 "request header timeout")
      if chunk.isEmpty then break
      chunks.modify (chunk :: ·)
      let mut offset := 0
      for byte in chunk do
        offset := offset + 1
        tail := (tail <<< 8) ||| byte.toUInt32
        if !setup && !resolved && tail &&& 0xffff == 0x0d0a then
          let line := Http.assemble (← chunks.get).reverse 0 (count + offset)
          let target ← Secret.withBytes line (fun bytes => pure (Http.requestLine bytes))
          let some (method, path) := target | throw (IO.userError "invalid request line")
          if caller.dropped path then return .error .dropped
          if let .error reply := Routes.resolve method path then return .error reply
          resolved := true
        if tail == 0x0d0a0d0a then break
      if tail == 0x0d0a0d0a then
        let head := Http.assemble (← chunks.get).reverse 0 (count + offset)
        let request ← try
            let some request := Http.request head limit credential (setup := setup) | throw (IO.userError "invalid request headers")
            pure request
          finally Secret.wipe head
        chunks.modify (·.drop 1)
        return .ok ⟨request, chunk, offset⟩
      count := count + chunk.size
    throw (IO.userError "invalid request headers")
  finally
    timer.stop
    for chunk in ← chunks.get do Secret.wipe chunk

/-- Each positive libuv read returns its destination allocation. Keep the
    chunks until the complete body can be copied once into its final buffer.
    Reads are allowed to settle so an outstanding promise cannot lose a chunk. -/
def readBody (socket : Stream) (frame : Frame) (size : USize)
    (alarm : Option (IO.Promise Unit) := none) : IO (Option ByteArray) := do
  let size := size.toNat
  let initial := min size (frame.tail.size - frame.start)
  let chunks ← IO.mkRef ([] : List ByteArray)
  let mut remaining := size - initial
  try
    while remaining > 0 do
      let some chunk ← recv socket (min remaining 65536) alarm | return none
      if chunk.isEmpty then throw (IO.userError "short request body")
      chunks.modify (chunk :: ·)
      remaining := remaining - chunk.size
    let suffix ← chunks.get
    return some (Id.run do
      let mut out := frame.tail.copySlice frame.start (Secret.buffer size) 0 initial
      let mut offset := initial
      for chunk in suffix.reverse do
        out := chunk.copySlice 0 out offset chunk.size
        offset := offset + chunk.size
      return out)
  finally
    for chunk in ← chunks.get do Secret.wipe chunk

/-- One alarm spans the whole body, so a client that stalls or trickles loses its slot
    and its received chunks are wiped. -/
private def timedBody (socket : Stream) (frame : Frame) (size : Nat) : IO Channel.Read := do
  let timer ← Timer.mk 5000 false
  try
    let alarm ← timer.next
    socket.arm
    match ← readBody socket frame size.toUSize (some alarm) with
    | some bytes => return .body bytes
    | none => return .timeout
  catch _ => return .malformed
  finally
    timer.stop
    Secret.wipe frame.tail

structure Handlers where
  channelBound : Nat
  sign : Nat → (USize → IO ByteArray) → IO.Promise Unit → IO Routes.Reply
  channel : Routes.Arrival → Nat → IO Channel.Read → IO.Promise Unit → IO Routes.Reply
  read : Routes.Route → Http.Request → IO Routes.Reply
  /-- The exact `Authorization` value that authenticates a read on the routable listener. -/
  credential : ByteArray := .empty

/-- A caller the routable listener cannot take for `/channel` or `/sign` is dropped once its
    request line names the path. An unauthenticated read is answered after the method, path
    and header checks and before its handler, so the answer never waits on node state. -/
private def readRequest (socket : Stream) (handlers : Handlers) (arrival : Routes.Arrival)
    (responded : IO.Promise Unit) : IO Routes.Reply := do
  let bound := max Wire.maxBodyBytes handlers.channelBound
  let framed ← try readFrame socket bound arrival.caller handlers.credential
    catch _ => return .error 400 "invalid request headers"
  let frame ← match framed with
    | .ok frame => pure frame
    | .error reply => return reply
  try
    let request := frame.request
    if request.method == "GET" then Secret.wipe frame.tail
    match Routes.resolve request.method request.path with
    | .error reply => return reply
    | .ok .sign =>
      if request.credential then return .dropped
      let expired ← IO.mkRef false
      let reply ← handlers.sign request.length (fun n => do
        match ← timedBody socket frame n.toNat with
        | .body bytes => return bytes
        | .timeout => expired.set true
        | .malformed => pure ()
        throw (IO.userError "incomplete request body")) responded
      return if ← expired.get then .error 408 "request body timeout" else reply
    | .ok .channel =>
      if request.credential then return .dropped
      handlers.channel arrival request.length (timedBody socket frame request.length) responded
    | .ok route =>
      unless arrival.caller.reads request.credential do return .unauthenticated
      handlers.read route request
  finally Secret.wipe frame.tail

private def reason : Nat → String
  | 200 => "OK"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 408 => "Request Timeout"
  | 409 => "Conflict"
  | 413 => "Content Too Large"
  | 422 => "Unprocessable Content"
  | 503 => "Service Unavailable"
  | 429 => "Too Many Requests"
  | 500 => "Internal Server Error"
  | _ => "Not Implemented"

private def Stream.send (socket : Stream) (header body : ByteArray) : IO Unit := do
  match socket with
  | .plain socket => await (← socket.send #[header, body])
  | .tls link =>
    socket.arm
    unless ← link.reply header body do throw (IO.userError "response write failed")

private def Stream.close : Stream → IO Unit
  | .plain socket => do try await (← socket.shutdown) catch _ => pure ()
  | .tls link => link.close

def sendReply (socket : Stream) (response : Routes.Reply) : IO Unit := do
  if response.status != 0 then
    let header := s!"HTTP/1.1 {response.status} {reason response.status}\r\nContent-Type: application/json\r\nContent-Length: {response.body.size}\r\nConnection: close\r\n\r\n"
    socket.send header.toUTF8 response.body

/-- Status zero is a dropped caller: the connection closes with nothing sent. -/
private def exchange (handlers : Handlers) (socket : Stream) (arrival : Routes.Arrival := {}) : IO Unit := do
  let responded ← IO.Promise.new
  try
    let response ← try readRequest socket handlers arrival responded
      catch _ => pure (Routes.Reply.error 500 "internal failure")
    sendReply socket response
  catch _ => pure ()
  finally
    responded.resolve ()
    socket.close

/-- Serves until the process ends, each connection on a thread of its own, in a place it takes on
    arrival and keeps until it closes. One without a place is closed unserved. `claims` names the
    members an arrival's address belongs to. A guardian starts only once, so an accept that failed is
    tried again after a moment, with a warning at most once a minute. -/
def serveEach (accept : IO α) (serve : α → IO Unit) (limits : Share.Limits := { common := maxConnections })
    (claims : α → BaseIO (List Nat) := fun _ => pure [])
    (finished : BaseIO Bool := pure false)
    (reject : α → BaseIO Unit := fun _ => pure ())
    (pending : IO Bool := pure true) : IO Unit := do
  let active ← Std.Mutex.new (α := List Share.Place × Bool) ([], false)
  let drained ← IO.Promise.new (α := Unit)
  let release : Share.Place → BaseIO Unit := fun place => active.atomically do
    let (held, closing) ← get
    let held := held.erase place
    set (held, closing)
    if closing && held.isEmpty then drained.resolve ()
  let loop : IO Unit := do
    let mut warnAt := 0
    while !(← finished) do
      unless ← pending do continue
      let peer ← try accept catch e =>
        if ← finished then break
        let now ← IO.monoMsNow
        if warnAt ≤ now then
          warnAt := now + 60000
          discard (IO.eprintln s!"WARNING: a connection could not be accepted, trying again: {e}").toBaseIO
        IO.sleep 10
        continue
      let members ← claims peer
      let place ← active.atomically do
        let (held, _) ← get
        let place := limits.assign held members
        if let some place := place then set (place :: held, false)
        return place
      if let some place := place then
        let _ ← IO.asTask (prio := .dedicated) do
          try serve peer
          finally release place
      else reject peer
  try loop
  finally
    -- The guardian wipes its credentials when the listener returns. Let any admitted
    -- connections finish using them first, including when accepting a connection raises.
    let pending : Bool ← active.atomically do
      let (held, _) ← get
      set (held, true)
      return !held.isEmpty
    if pending then discard <| IO.wait drained.result?

def serveWith (socket : TCP.Socket) (handlers : Handlers) : IO Unit := do
  serveEach (do await (← socket.accept)) fun peer => exchange handlers (.plain peer)

/-- The routable listener serves TLS 1.3 only. `pins` holds each address a pinned endpoint of
    this node can be reached at, with that endpoint (`Http.arrivalPins`). A connection that
    arrived anywhere else is closed unserved. Every other one has five seconds from its arrival for
    its handshake and its request head together, and the request is read as what the handshake proved
    of its caller, at the endpoint as the manifest writes it. `book` holds the other members'
    addresses, which share the kept places equally. -/
def serveTls (listener : Http.Listener) (tls : Http.Tls) (pins : List (String × String)) (book : Share.Book)
    (handlers : Handlers) : IO Unit := do
  let accept := do
    let link ← (← listener.accept).getDM (throw (IO.userError "accept failed"))
    let _ ← link.arm 5000
    return link
  let limits := { common := maxConnections - keptConnections, each := keptConnections / book.members.length }
  serveEach accept (limits := limits) (claims := fun link => do book.claims (← link.source))
    (reject := Http.Link.close) fun link => do
    try
      let arrival ← link.arrivedAt
      if let some (_, endpoint) := pins.find? (some ·.1 == arrival) then
        if let some caller := Routes.Caller.ofCode (← link.admit tls) then
          exchange handlers (.tls link) ⟨endpoint, caller⟩
    finally link.close

/-- Both phases use the same native listener, including the transition to plain loopback. -/
def serveNativePlain (listener : Http.Listener) (handlers : Handlers) : IO Unit := do
  let accept := do
    (← listener.accept).getDM (throw (IO.userError "accept failed"))
  serveEach accept (reject := Http.Link.close) fun link => exchange handlers (.tls link)

end Node.Server
