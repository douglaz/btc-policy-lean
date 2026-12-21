import Node.Envelope

namespace Node.Keys

open Configuration (Error)

/-- The read credential opens reads and must repeat neither PIN, nor a PIN slot verifier, nor
    the coordinator scalar. -/
def checkReadCredential (config : Configuration.Loaded) : ExceptT Error IO Unit := do
  let some credential := config.readCredential | return
  let text := credential.extract 7 credential.size
  try
    for slot in config.pinSlots.list do
      if (← slot.read text).matched != 0 then throw .readAuthReuse
    -- Decoded once: the compiler merges two equal decodes into one array, and a wipe of the
    -- first would then hand zeros to the second. `loadKey` consumes the bytes, so it is last.
    let secret := Envelope.decodeHex text
    try
      if ← Secret.slotsHold config.pinSlots.first.store secret then throw .readAuthReuse
      match ← Secret.loadKey secret with
      | .ok key =>
        if (← Secret.publicKey key) == some config.coordinator then throw .readAuthReuse
      | .error 1 => pure ()
      | .error _ => throw .keyLock
    finally Secret.wipe secret
  finally Secret.wipe text

def generate : ExceptT Error IO Secret.Key := do
  let some key ← Secret.generateKey | throw .keyLock
  return key

/-- Deterministic draw for the enrollment tests. `loadKey` consumes each draw in place. -/
def generateFrom (draw : BaseIO (Option ByteArray)) : ExceptT Error IO Secret.Key := do
  for _ in [:64] do
    let some scalar ← draw | throw .keyLock
    match ← Secret.loadKey scalar with
    | .ok key => return key
    | .error 1 => continue
    | .error _ => throw .keyLock
  throw .keyLock

end Node.Keys
