import Lean.Data.Json
import Node.Wire
import Verifier.Encoding
import Verifier.Bytes

namespace Node.Routes

open Lean

inductive Route where
  | sign | channel | events | health | pending
  deriving BEq

structure Reply where
  status : Nat
  body : ByteArray := ByteArray.empty

def Reply.json (status : Nat) (body : Json) : Reply :=
  ⟨status, body.compress.toUTF8⟩

def Reply.error (status : Nat) (detail : String) : Reply :=
  .json status (.mkObj [("error", .str detail)])

def resolve (method path : String) : Except Reply Route := do
  let path := match path.splitOn "?" with
    | "/events" :: _ => "/events"
    | _ => path
  let route ← match path with
    | "/sign" => pure .sign
    | "/channel" => pure .channel
    | "/events" => pure .events
    | "/healthz" => pure .health
    | "/pending" => pure .pending
    | _ => throw { status := 404 }
  let expected := if route == .sign || route == .channel then "POST" else "GET"
  unless method == expected do throw { status := 405 }
  return route

/-- Who a connection is. A loopback listener takes every caller as the local machine. A TLS
    listener learns from the handshake which sealed key the caller's certificate is bound to. -/
inductive Caller where
  | loopback | anonymous | coordinator
  | member (index : Nat)
  deriving BEq, Repr

/-- The handshake's answer. Zero is a failed handshake, 3 never names a caller. -/
def Caller.ofCode : UInt32 → Option Caller
  | 0 | 3 => none
  | 1 => some .anonymous
  | 2 => some .coordinator
  | code => some (.member (code.toNat - 4))

/-- A connection as the listener took it: the pinned endpoint it arrived at and its caller. -/
structure Arrival where
  endpoint : String := ""
  caller : Caller := .loopback

/-- On a TLS listener `/channel` is for a certificate bound to a sealed member channel key and
    `/sign` for one bound to the coordinator auth key. Any other caller of either path is
    dropped with no answer, before the method is checked or a body byte is read. -/
def Caller.dropped (caller : Caller) (path : String) : Bool :=
  match caller, path with
  | .loopback, _ | .member _, "/channel" | .coordinator, "/sign" => false
  | _, "/channel" | _, "/sign" => true
  | _, _ => false

/-- On a TLS listener a read answers the coordinator's certificate or the read credential.
    A member's channel certificate does not authenticate a read. -/
def Caller.reads (caller : Caller) (credential : Bool) : Bool :=
  caller == .loopback || caller == .coordinator || credential

/-- The answer to an unauthenticated read: HTTP 401 and no body. -/
def Reply.unauthenticated : Reply := ⟨401, .empty⟩

/-- Status zero closes the connection with nothing sent. -/
def Reply.dropped : Reply := ⟨0, .empty⟩

def commitmentHex (id : Nat) : String :=
  Verifier.hexEncode (Verifier.Encoding.be 32 id)

def readSign (length : Nat) (readBody : USize → IO ByteArray) (keepRelay := false)
    (revision := 5) : IO (Except Reply Wire.Body) := do
  return (← Wire.readBody length readBody keepRelay revision).mapError fun
    | .tooLarge => .error 413 "request body exceeds 1048576 bytes"
    | .unreadable => .error 400 "request body could not be read"
    | .malformed => .error 400 "invalid signing request"

end Node.Routes
