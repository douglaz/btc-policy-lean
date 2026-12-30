import Node.Enroll
import Lean.Data.Json

namespace Tests.NodeTest.Config

open Lean Node.Configuration

/-- One PIN slot as the test ceremony enrolled it. A guardian holds its slots in memory, so
    the case hands them to the parser beside the file. -/
private structure Slot where
  version : Nat := 19
  passes : Nat
  memory : Nat
  lanes : Nat
  salt : String
  verifier : String
  roleMask : Nat
  deriving FromJson

private def Slot.parts (slot : Slot) : IO (Node.Argon2.Params × ByteArray × ByteArray × UInt8) := do
  let some salt := Verifier.hexDecode slot.salt | throw (IO.userError "config suite slot salt is not hex")
  let some verifier := Verifier.hexDecode slot.verifier
    | throw (IO.userError "config suite slot verifier is not hex")
  let params : Node.Argon2.Params :=
    ⟨slot.version.toUInt32, slot.passes.toUInt32, slot.memory.toUInt32, slot.lanes.toUInt32, 32⟩
  return (params, salt, verifier, slot.roleMask.toUInt8)

/-- A candidate PIN in hex and the class the loaded slots must give it. -/
private structure Probe where
  pin : String
  verdict : String
  deriving FromJson

private structure Case where
  name : String
  file : String
  signing : String
  channel : String
  status : Nat
  diagnostic : String
  slots : Array Slot
  /-- What an accepted configuration must load, where the case names it. -/
  horizon : Option Nat := none
  slack : Option Nat := none
  listenHost : Option String := none
  pins : Option (Array Probe) := none
  /-- The Carrier cost the slots must give, as version, passes, KiB and lanes. -/
  carrier : Option (Array Nat) := none
  deriving FromJson

private def className : PinClass → String
  | .normal => "normal"
  | .duress => "duress"
  | .invalid => "invalid"

private def checkConfig (file : ByteArray) (slots : PinSlots) (case : Case) :
    ExceptT Error IO (Loaded × Prepared) := do
  let (cfg, _) ← liftExcept (parseRevisionFive file slots)
  let channel ← liftExcept cfg.prepare
  Node.Keys.checkReadCredential cfg
  let some signing := Verifier.hexDecode case.signing | throw .keyPublic
  let some channelKey := Verifier.hexDecode case.channel | throw .keyPublic
  if !cfg.vault.signingKeys.contains signing then throw .signingMembership
  if channel.own.signing != signing then throw .ownSigning
  liftExcept (cfg.checkChannelKey channel channelKey)
  pure (cfg, channel)

/-- What the routable listener pins against. The system's text for a local address becomes
    the one canonical endpoint, an IPv4-mapped address as its IPv4 endpoint, and a pinned
    endpoint is read as its host and port. -/
private def addressForms : Bool :=
  let literal := Verifier.SocketAddress.literal
  let read := fun text => (Verifier.SocketAddress.parse text).map fun parsed => (parsed.host, parsed.port)
  [literal "10.25.0.1" 19001 == some "10.25.0.1:19001",
   literal "::ffff:10.25.0.1" 19001 == some "10.25.0.1:19001",
   literal "fd00:0:0:0:0:0:0:1" 19001 == some "[fd00::1]:19001",
   literal "::1.2.3.4" 19001 == some "[::102:304]:19001",
   literal "fe80::1%eth0" 19001 == none,
   literal "node0.vault.test" 19001 == none,
   read "10.25.0.1:19001" == some ("10.25.0.1", 19001),
   read "[fd00::1]:19001" == some ("fd00::1", 19001),
   read "node0.vault.test:19001" == some ("node0.vault.test", 19001),
   read "fd00::1:19001" == none,
   read "[fd00::1]" == none].all id

def run (dir : System.FilePath) : IO UInt32 := do
  let cases : Array Case ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "cases.json")) >>= fromJson?)
  if cases.isEmpty then throw (IO.userError "config suite has no cases")
  unless addressForms do
    IO.eprintln "config: a canonical address form differs"
    return 1
  let mut failed := 0
  let mut probes := 0
  for case in cases do
    let source ← IO.FS.readBinFile (dir / case.file)
    let #[first, second] := case.slots | throw (IO.userError s!"config {case.name}: two slots expected")
    let result ← (checkConfig source (← PinSlots.load (← first.parts) (← second.parts)) case).run
    let (status, diagnostic) := match result with
      | .ok _ => (0, "")
      | .error failure => failure.diagnostic
    if status.toNat != case.status || diagnostic != case.diagnostic then
      IO.eprintln (s!"config {case.name}: expected {case.status} {case.diagnostic}, got {status} {diagnostic}".trimAsciiEnd.toString)
      failed := failed + 1
      continue
    if let .ok (loaded, prepared) := result then
      let p := carrierParams loaded.pinSlots
      if #[p.version.toNat, p.passes.toNat, p.memoryKiB.toNat, p.lanes.toNat] != case.carrier.getD #[19, 2, 48, 2] ||
          p.outputBytes != 32 then
        IO.eprintln s!"config {case.name}: wrong carrier parameters"
        return 1
      unless case.horizon.all (· == loaded.deliveryHorizon) && case.slack.all (· == loaded.combineSlack) do
        IO.eprintln s!"config {case.name}: wrong export window"
        return 1
      unless case.listenHost.all (· == prepared.listenHost) &&
          prepared.routable == (prepared.listenHost != "127.0.0.1") do
        IO.eprintln s!"config {case.name}: wrong listener address"
        return 1
      for probe in case.pins.getD #[] do
        let some pin := Verifier.hexDecode probe.pin | throw (IO.userError "config suite has a PIN probe that is not hex")
        let fills ← IO.mkRef 0
        let verdict := className (← loaded.pinSlots.classify pin fun phase => do
          if phase == "fill" then fills.modify (· + 1))
        unless (← fills.get) == 2 do
          throw (IO.userError s!"PIN check did not run Argon2id on both slots: {case.name}")
        unless verdict == probe.verdict do
          throw (IO.userError s!"PIN slot class differs: {case.name} expected {probe.verdict}, got {verdict}")
        probes := probes + 1
  if failed > 0 then return 1
  if probes == 0 then throw (IO.userError "config suite probed no PIN")
  IO.println s!"config suite: PASS ({cases.size} configurations, {probes} PIN probes)"
  return 0

@[noinline] private def hasNonzeroByte (bytes : @& ByteArray) : BaseIO Bool :=
  pure (Node.Secret.anyByte bytes (· != 0))

private def checkWipe (name : String) (scope : (ByteArray → IO ByteArray) → IO ByteArray) : IO Unit := do
  let retained ← scope fun bytes => do
    unless ← hasNonzeroByte bytes do
      throw (IO.userError s!"{name} did not supply a nonzero buffer")
    return bytes
  if ← hasNonzeroByte retained then
    throw (IO.userError s!"buffer was not wiped for {name}")

/-- A wipe of a value that the program was built with, and a key loaded from one. Both leave it as it was. -/
def wipeConstant : IO UInt32 := do
  Node.Secret.wipe "public constant".toUTF8
  let refused := (← Node.Secret.loadKey "a constant of thirty-two bytes..".toUTF8) matches .error 2
  let kept := "public constant".toUTF8.toList.length == 15 &&
    !Node.Secret.anyByte "public constant".toUTF8 (· == 0) &&
    !Node.Secret.anyByte "a constant of thirty-two bytes..".toUTF8 (· == 0)
  IO.println s!"refused {refused}, kept {kept}"
  return 0

def wipes : IO UInt32 := do
  let pin := "public wipe fixture".toUTF8
  let params : Node.Argon2.Params := { passes := 1, memoryKiB := 8, lanes := 1 }
  let salt := "public test salt".toUTF8
  checkWipe "PIN hash input" (PinSlot.withHashInput salt pin)
  checkWipe "Argon2id output" fun use =>
    Node.Argon2.withDigest params pin salt .empty .empty use
  checkWipe "tagged hash output" (Node.TaggedHash.withTaggedHash "wipe fixture" pin)
  let some drawn ← Node.Secret.randomBytes 32 | throw (IO.userError "no randomness")
  let shared ← IO.mkRef drawn
  unless (← Node.Secret.loadKey (← shared.get)) matches .error 2 do
    throw (IO.userError "a key was loaded from bytes with another holder")
  if ← hasNonzeroByte (← shared.get) then throw (IO.userError "a refused scalar was not wiped")
  -- The locked slot store after its explicit wipe, as a guardian that stops leaves it.
  let slots ← PinSlots.load (params, salt, .mk (Array.replicate 32 7), 7) (params, salt, .mk (Array.replicate 32 9), 9)
  let store := slots.first.store
  let verifier := ByteArray.mk (Array.replicate 32 9)
  let roleDigest := ByteArray.mk (Array.replicate 32 8)
  let held ← Node.Secret.slotsHold store verifier
  unless (← Node.Secret.readSlot store 1 verifier roleDigest) == 0xff01 do
    throw (IO.userError "the PIN slot did not return one match and role reading")
  Node.Secret.wipeSlots store
  if !held || (← Node.Secret.slotsHold store verifier) || (← Node.Secret.slotSalt store 0).size != 0 ||
      (← Node.Secret.readSlot store 1 verifier roleDigest) >>> 8 != 0 then
    throw (IO.userError "the PIN slot store kept a slot after its wipe")
  IO.println "config wipes: PASS (PIN hash input, Argon2id output, tagged hash output, shared scalar, PIN slot store)"
  return 0

/-- The ceremony's PIN prompt alone: two different lines with the terminal echo off. -/
def pins : IO UInt32 := do
  -- As in the ceremony: a quit signal during the read must leave no core image of the buffer.
  unless ← Node.Secret.hardenProcess do return Error.hardening.diagnostic.1
  match ← Node.Enroll.readPins.run with
  | .error failure =>
    IO.eprintln failure.diagnostic.2
    return failure.diagnostic.1
  | .ok (normal, duress) =>
    Node.Secret.wipe normal
    Node.Secret.wipe duress
    IO.println "PIN lines accepted"
    return 0

def storage (path : String) (allowDurable : Bool) : IO UInt32 := do
  match ← Node.Secret.openConfig path allowDurable with
  | .error code =>
    let failure := if code == 2 then Error.durableStorage else Error.configRead
    IO.eprintln failure.diagnostic.2
    return failure.diagnostic.1
  | .ok (bytes, isVolatile) =>
    unless isVolatile do IO.eprintln "WARNING: configuration filesystem is not tmpfs or ramfs"
    IO.println s!"configuration file read ({bytes.size} bytes)"
    return 0

end Tests.NodeTest.Config
