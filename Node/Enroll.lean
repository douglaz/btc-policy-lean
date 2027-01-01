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

/-- This IO call reads the role byte before the enclosing scope wipes its digest. -/
@[noinline] private def maskRole (digest : @& ByteArray) (role : UInt8) : BaseIO UInt8 :=
  return Secret.byteAt digest 0 ^^^ role

/-- One unlabelled slot, written into slot `index` of the locked store. The Argon2id output is
    hashed twice inside its scope and never stored, and the verifier goes from its wiped digest
    straight into locked memory. -/
def slot (store : Secret.SlotStore) (index : UInt8) (params : Argon2.Params) (salt : @& ByteArray)
    (pin : @& ByteArray) (role : UInt8) : ExceptT Error IO Configuration.PinSlot := do
  let stored : Bool ← (Argon2.withDigest params pin salt .empty .empty fun output =>
    Configuration.PinSlot.withHashInput salt output fun message =>
      TaggedHash.withTaggedHash "btc-policy/pin-verifier/v0" message fun verifier =>
        TaggedHash.withTaggedHash "btc-policy/pin-role/v0" message fun digest => do
          Secret.putSlot store index salt verifier (← maskRole digest role) : IO Bool)
  unless stored do throw Error.keyLock
  return ({ params, store, index } : Configuration.PinSlot)

/-- The two slots in one locked store, in an order drawn from the system generator for this
    process alone. The salts are compared in place and wiped once stored. -/
def slots (cost : Argon2.Params) (normal duress : @& ByteArray) : ExceptT Error IO Configuration.PinSlots := do
  let first ← random 16
  let second ← random 16
  let coin ← random 1
  try
    if Secret.equalBytes first second then throw .equalSalts
    let some store ← Secret.createSlots | throw .keyLock
    -- The coin's low bit is the Normal PIN's slot.
    let normalAt := Secret.byteAt coin 0 &&& 1
    let a ← slot store normalAt cost first normal 0
    let b ← slot store (1 - normalAt) cost second duress 1
    return if normalAt == 0 then ⟨a, b⟩ else ⟨b, a⟩
  finally
    Secret.wipe first
    Secret.wipe second
    Secret.wipe coin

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
    of this member's own entry, signed with the key the guardian holds, with the values of the
    template that the signature does not cover. -/
def endorse (signing : Secret.Key) (signingPublic channelPublic : ByteArray) (template : ByteArray)
    (pilot overridden : Bool) : ExceptT Error IO (String × Configuration.Local) := do
  let unsigned ← liftExcept (Configuration.parseUnsigned template)
  liftExcept (Configuration.checkPilot unsigned.network pilot overridden)
  unless hexEncode signingPublic == unsigned.signing do throw .ownSigning
  unless hexEncode channelPublic == unsigned.channelKey do throw .ownChannel
  let some signature ← Secret.signDigest signing unsigned.digest | throw .keyLock
  return (hexEncode signature, unsigned.values)

end Node.Enroll
