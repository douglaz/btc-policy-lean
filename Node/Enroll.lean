import Node.Keys

/-! The guardian's own secrets: the two PIN slots it enrolls in memory, and the endorsement
    it signs with the key it holds. No secret leaves the guardian process. -/

namespace Node.Enroll

open Configuration (Error)
open Verifier (hexEncode)

/-- The cost every real PIN slot carries. -/
def pinCost (weak : Bool) : Argon2.Params :=
  if weak then ⟨19, 1, 32, 1, 32⟩ else ⟨19, 3, 65536, 4, 32⟩

private def random (count : UInt32) : ExceptT Error IO ByteArray := do
  let some bytes ← Secret.randomBytes count | throw .keyLock
  return bytes

/-- This IO call copies the complete digest before the enclosing scope wipes it. -/
@[noinline] private def copyDigest (digest : @& ByteArray) : BaseIO ByteArray := do
  let mut copy := ByteArray.emptyWithCapacity digest.size
  for i in [:digest.size] do
    copy := copy.push (Secret.byteAt digest i)
  return copy

/-- This IO call reads the role byte before the enclosing scope wipes its digest. -/
@[noinline] private def maskRole (digest : @& ByteArray) (role : UInt8) : BaseIO UInt8 :=
  return Secret.byteAt digest 0 ^^^ role

/-- One unlabelled slot. The Argon2id output is hashed twice inside its scope and never stored. -/
def slot (params : Argon2.Params) (salt : ByteArray) (pin : @& ByteArray) (role : UInt8) :
    IO Configuration.PinSlot := do
  let blank : Configuration.PinSlot := { params, salt, verifier := .empty, roleMask := 0 }
  Argon2.withDigest params pin salt .empty .empty fun output =>
    blank.withHashInput output fun message => do
      let verifier ← TaggedHash.withTaggedHash "btc-policy/pin-verifier/v0" message (copyDigest ·)
      let mask ← TaggedHash.withTaggedHash "btc-policy/pin-role/v0" message (maskRole · role)
      return { blank with verifier, roleMask := mask }

/-- The two slots in an order drawn from the system generator for this process alone. -/
def slots (cost : Argon2.Params) (normal duress : @& ByteArray) : ExceptT Error IO Configuration.PinSlots := do
  let first ← random 16
  let second ← random 16
  if first == second then throw .equalSalts
  let coin ← random 1
  let a ← slot cost first normal 0
  let b ← slot cost second duress 1
  return if Secret.byteAt coin 0 &&& 1 == 0 then ⟨a, b⟩ else ⟨b, a⟩

def readPins : ExceptT Error IO (ByteArray × ByteArray) := do
  let some (normal, duress) ← Secret.readPinLines | throw .pinInput
  -- Compared in place: the derived equality would box a copy of each PIN.
  if Secret.equalBytes normal duress then
    Secret.wipe normal
    Secret.wipe duress
    throw .pinInput
  return (normal, duress)

def publicKeys (signing : Secret.Key) : ExceptT Error IO (ByteArray × ByteArray) := do
  let some signingPublic ← Secret.publicKey signing | throw .keyPublic
  let some channel ← Secret.channelKey signing | throw .channelDerivation
  let some channelPublic ← Secret.publicKey channel | throw .channelDerivation
  return (signingPublic, channelPublic)

/-- Checks the unsigned template with the shared validator and returns the MAN-6 endorsement
    of this member's own entry, signed with the key the guardian holds. -/
def endorse (signing : Secret.Key) (signingPublic channelPublic : ByteArray) (template : ByteArray)
    (pilot : Bool) : ExceptT Error IO String := do
  let unsigned ← liftExcept (Configuration.parseUnsigned template)
  liftExcept (Configuration.checkPilot unsigned.network pilot)
  unless hexEncode signingPublic == unsigned.signing do throw .ownSigning
  unless hexEncode channelPublic == unsigned.channelKey do throw .ownChannel
  let some signature ← Secret.signDigest signing unsigned.digest | throw .keyLock
  return hexEncode signature

end Node.Enroll
