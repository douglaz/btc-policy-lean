import Node.Guardian
import Node.Carrier
import Verifier.Bytes
import Lean.Data.Json

namespace Tests.NodeTest.Kdf

open Lean
open Node

private def repeatByte (size : Nat) (byte : UInt8) : ByteArray := Id.run do
  let mut result := ByteArray.emptyWithCapacity size
  for _ in [:size] do result := result.push byte
  return result

private def bytes (name value : String) : IO ByteArray :=
  match Verifier.hexDecode value with
  | some result => pure result
  | none => throw (IO.userError s!"KDF vector {name}: invalid hex")

private def assertDigest (name : String) (expected : ByteArray) (actual : ByteArray) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"KDF vector {name}: digest mismatch ({Verifier.hexEncode actual})")

private structure Vector where
  name : String
  password : String
  salt : String
  secret : String
  associated : String
  version : Nat
  passes : Nat
  memory : Nat
  lanes : Nat
  expected : String
  carrier : Option String := none
  deriving FromJson

def vectors (file : System.FilePath) : IO UInt32 := do
  let blake ← bytes "RFC 7693" ("ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1" ++
    "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")
  Blake2b.withDigest "abc".toUTF8 64 (assertDigest "RFC 7693" blake)
  let expected ← bytes "RFC 9106 §5.3" "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659"
  let p : Argon2.Params := { passes := 3, memoryKiB := 32, lanes := 4 }
  Argon2.withDigest p (repeatByte 32 1) (repeatByte 16 2) (repeatByte 8 3) (repeatByte 12 4)
    (assertDigest "RFC 9106 §5.3" expected)
  let cases : Array Vector ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  if cases.isEmpty then throw (IO.userError "KDF vectors: no independent cases")
  for case in cases do
    let expected ← bytes case.name case.expected
    let p : Argon2.Params := {
      version := case.version.toUInt32
      passes := case.passes.toUInt32
      memoryKiB := case.memory.toUInt32
      lanes := case.lanes.toUInt32
      outputBytes := expected.size.toUInt32 }
    let password ← bytes case.name case.password
    let salt ← bytes case.name case.salt
    Argon2.withDigest p password salt
      (← bytes case.name case.secret) (← bytes case.name case.associated) (assertDigest case.name expected)
    if let some carrier := case.carrier then
      let expected := Verifier.Encoding.bigValue (← bytes case.name carrier)
      unless (← Carrier.stretch p salt password) == expected do
        throw (IO.userError "Carrier identity differs from the independent vector")
  unless cases.any (·.carrier.isSome) do throw (IO.userError "KDF vectors: missing Carrier case")
  IO.println s!"KDF vectors: PASS (RFC 7693, RFC 9106 and {cases.size} independent cases)"
  return 0

private def equalDigest (a b : @& ByteArray) : Bool := Id.run do
  let mut difference : UInt8 := 0
  for i in [:b.size] do
    difference := difference ||| (Node.Secret.byteAt a i ^^^ Node.Secret.byteAt b i)
  return a.size == b.size && difference == 0

private def timed (name : String) (evaluate : (String → IO Unit) → IO Bool) : IO Nat := do
  let start ← IO.monoNanosNow
  let previous ← IO.mkRef start
  let phase := fun label => do
    let now ← IO.monoNanosNow
    let elapsed := now - (← previous.get)
    previous.set now
    IO.println s!"{name} {label} ns={elapsed}"
    (← IO.getStdout).flush
  let equal ← evaluate phase
  if !equal then throw (IO.userError s!"KDF timing {name}: digest mismatch")
  phase "finalize-and-wipe"
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name} elapsed ns={elapsed}"
  return elapsed

private def floorParams : Argon2.Params := { passes := 4, memoryKiB := 262144, lanes := 1 }

private def timedArgon (name : String) (password salt expected : ByteArray) : IO Nat :=
  timed name fun phase => Argon2.withDigest floorParams password salt ByteArray.empty ByteArray.empty
    (fun result => pure (equalDigest result expected)) phase

def timing (file : System.FilePath) : IO UInt32 := do
  let values : List String ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let [n, d, c] := values | throw (IO.userError "KDF timing: expected three reference digests")
  let pin := "public timing pin".toUTF8
  let slots ← Configuration.PinSlots.load (floorParams, repeatByte 16 1, ← bytes "first slot" n, 0)
    (floorParams, repeatByte 16 2, ← bytes "second slot" d, 0)
  let (first, second) := (slots.first, slots.second)
  let firstSlot ← timed "first-slot" fun phase => return (← first.read pin phase).matched != 0
  let secondSlot ← timed "second-slot" fun phase => return (← second.read pin phase).matched != 0
  let carrier ← timedArgon "carrier" (repeatByte 32 3) (repeatByte 32 4) (← bytes "carrier" c)
  IO.println s!"spend KDF total ns={firstSlot + secondSlot + carrier}"
  return 0

private def publicKeys (signing : Secret.Key) : IO (String × String) := do
  let some signingPublic ← Secret.publicKey signing
    | throw (IO.userError "signing public key failed")
  let some channel ← Secret.channelKey signing
    | throw (IO.userError "channel key derivation failed")
  let some channelPublic ← Secret.publicKey channel
    | throw (IO.userError "channel public key failed")
  return (Verifier.hexEncode signingPublic, Verifier.hexEncode channelPublic)

private def parentOf (scalar : ByteArray) : ExceptT Configuration.Error IO Secret.Key := do
  match ← Secret.loadKey scalar with
  | .ok key => return key
  | .error _ => throw .keyLock

/-- WIR-33's keys, from a published parent secret. -/
def keyVector (scalar : String) : IO UInt32 := do
  let .ok made ← (Keys.make (do parentOf (← bytes "key vector" scalar))).run
    | throw (IO.userError "key vector refused")
  let (signingPublic, channelPublic) ← publicKeys made.signing
  IO.println (Verifier.hexEncode made.parentPublic)
  IO.println signingPublic
  IO.println channelPublic
  return 0

/-- `MAN-16`: a MAC whose left half is the group order, or makes the child key zero, at either step
    of the parent 1. The guardian must take the keys of the second parent, 2. A guardian that asked for
    another child number would get a valid child of the first one here. -/
def keyRedraw : IO UInt32 := do
  let order := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
  let scalar := Verifier.Encoding.be 32
  -- Through a reference, so that no scalar is a constant of the program, which no key takes.
  let load := fun (secret : Nat) => do parentOf (scalar (← (← IO.mkRef secret).get))
  let real := fun (secret : Nat) (chain : ByteArray) => do
    let .ok key ← (load secret).run | throw (IO.userError "key redraw scalar")
    let some point ← Secret.publicKey key | throw (IO.userError "key redraw point")
    let data := point ++ ⟨#[0, 0, 0, 0]⟩
    let digest := Verifier.hmacSha512 chain data
    return (data, digest.extract 32 64, (Verifier.Encoding.bigValue (digest.extract 0 32) + secret) % order)
  let (first, chain, middle) ← real 1 Verifier.ExtendedPublicKey.guardianChainCode
  let (second, _, _) ← real middle chain
  let .ok expected ← (Keys.make (load 2)).run | throw (IO.userError "key redraw reference")
  let expected ← publicKeys expected.signing
  let mut refused := 0
  for (data, secret) in [(first, 1), (second, middle)] do
    for left in [order, order - secret] do
      let mac := fun key message =>
        if message == data then scalar left ++ (Verifier.hmacSha512 key message).extract 32 64
        else Verifier.hmacSha512 key message
      let draws ← IO.mkRef 0
      let .ok made ← (Keys.make (do draws.modify (· + 1); load (← draws.get)) mac).run
        | throw (IO.userError "key redraw: no key was made")
      unless (← draws.get) == 2 && (← publicKeys made.signing) == expected do
        throw (IO.userError "key redraw: an invalid child did not draw a new parent secret")
      refused := refused + 1
  IO.println s!"drawn again after {refused} invalid children"
  return 0

def scalarCheck (hex : String) : IO UInt32 := do
  match ← Secret.loadKey (← bytes "scalar" hex) with
  | .error 1 => IO.println "rejected"
  | .error _ => throw (IO.userError "scalar check could not lock key")
  | .ok key =>
    let some publicKey ← Secret.publicKey key | throw (IO.userError "scalar check public key failed")
    IO.println (Verifier.hexEncode publicKey)
  return 0

/-- These IO calls read their input before the caller wipes it. A pure `let` could be moved
    past the wipe. -/
@[noinline] private def decoded (text : @& ByteArray) (size : Nat) : BaseIO (Option ByteArray) :=
  return Secret.decodeHex text size

@[noinline] private def joinedPair (high low : @& ByteArray) : BaseIO ByteArray :=
  return Secret.joined [high, low]

/-- The ceremony's enrollment, with the draw read from standard input so the scan knows the
    scalar: two hex lines through the locked line reader, then the two PIN lines. The keys are
    dropped once the public values are printed. With `positive` a copy of the draw is kept. -/
def keyHeap (positive : Bool) : IO UInt32 := do
  let retained ← IO.mkRef ByteArray.empty
  -- The line reader takes 63 bytes, so the 64 hex digits come as two lines of 32.
  let draw : BaseIO (Option ByteArray) := do
    let some (first, second) ← Secret.readPinLines | return none
    let high ← decoded first 16
    let low ← decoded second 16
    Secret.wipe first
    Secret.wipe second
    let some high := high
      | if let some bytes := low then Secret.wipe bytes
        return none
    let some low := low | Secret.wipe high; return none
    let scalar := some (← joinedPair high low)
    Secret.wipe high
    Secret.wipe low
    if positive then
      if let some drawn := scalar then retained.set (drawn.copySlice 0 .empty 0 drawn.size)
    return scalar
  let cost : Argon2.Params := { passes := 1, memoryKiB := 8, lanes := 1 }
  let .ok made ← (Keys.make (Keys.generateFrom draw)).run | throw (IO.userError "key heap could not make keys")
  let (signingPublic, channelPublic) ← publicKeys made.signing
  let some (normal, duress) ← Secret.readPinLines | throw (IO.userError "key heap input")
  let enrolled ← try (Enroll.slots cost normal duress).run
    finally Secret.wipe normal; Secret.wipe duress
  let .ok slots := enrolled | throw (IO.userError "key heap enrollment failed")
  let saltText := fun (slot : Configuration.PinSlot) => do
    Secret.withBytes (← Secret.slotSalt slot.store slot.index) fun salt => pure (Verifier.hexEncode salt)
  let stdout ← IO.getStdout
  stdout.putStrLn s!"READY {signingPublic} {channelPublic} {← saltText slots.first} {← saltText slots.second}"
  stdout.flush
  -- The scanner terminates the child after reading its writable mappings. The slots stay held
  -- until then, as a guardian holds them while it serves.
  IO.sleep 30000
  Secret.wipeSlots slots.first.store
  if positive && (← retained.get).isEmpty then
    throw (IO.userError "key heap positive control lost its draw")
  return 0

/-- A guardian whose parent secret the test holds, so a test can also sign as that member. The production
    node has no such mode: its secret is drawn in the process and never read from anywhere. `limits`
    are the backend's times in milliseconds, scaled down so that a long scan takes seconds. -/
def guardian (arguments : List String) (limits : Rpc.Limits := {}) : IO UInt32 := do
  let some host := Guardian.Host.parse arguments ⟨[], "", none, false, false, false⟩
    | throw (IO.userError "invalid test guardian host values")
  let held : ExceptT Configuration.Error IO Secret.Key := do
    let some line ← Secret.readLockedLine "" 64 | throw .keyLock
    try
      let scalar ← line.withBytes (α := Option ByteArray) fun text => liftM (decoded text 32)
      let some scalar := scalar | throw .keyLock
      parentOf scalar
    finally line.wipe
  Guardian.run host held limits

end Tests.NodeTest.Kdf
