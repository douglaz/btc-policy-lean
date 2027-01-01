namespace Node.Secret

/-- The caller owns the memory and must finish reading it before this call.
    Any reference to the same array sees the zeros: a caller's frame, a promise and a socket's write
    queue often hold one more, so the shim cannot refuse it. It leaves a constant as it is and says so. -/
@[extern "btc_policy_node_wipe_bytes"]
opaque wipe (bytes : @& ByteArray) : BaseIO Unit := pure ()

def buffer (size : Nat) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity size
  for _ in [:size] do
    bytes := bytes.push 0
  return bytes

@[inline] def put (bytes : ByteArray) (index : Nat) (value : UInt8) : ByteArray :=
  if h : index < bytes.size then bytes.set index value h else bytes

@[inline] def byteAt (bytes : @& ByteArray) (index : Nat) : UInt8 :=
  if h : index < bytes.size then bytes[index] else 0

/-- Tests the bytes in place. `ByteArray.data` would box an unwiped copy of every byte. -/
def anyByte (bytes : @& ByteArray) (p : UInt8 → Bool) : Bool := Id.run do
  for i in [:bytes.size] do
    if p (byteAt bytes i) then return true
  return false

/-- Compare borrowed buffers directly. Derived `ByteArray` equality materializes
    both buffers as boxed arrays. Every byte of equal-length inputs is compared. -/
def equalBytes (left right : @& ByteArray) : Bool := Id.run do
  if left.size != right.size then return false
  let mut difference : UInt8 := 0
  for i in [:left.size] do
    difference := difference ||| (byteAt left i ^^^ byteAt right i)
  return difference == 0

def withBytes (bytes : ByteArray) (use : ByteArray → IO α) : IO α := do
  try use bytes finally wipe bytes

/-- Renders the payload directly into the caller's final-size frame. -/
def frameHex (head payload tail : @& ByteArray) : ByteArray := Id.run do
  let stop := head.size + payload.size * 2
  let mut body := head.copySlice 0 (buffer (stop + tail.size)) 0 head.size
  let hex := "0123456789abcdef".toUTF8
  for i in [:payload.size] do
    let value := byteAt payload i
    body := put body (head.size + 2*i) (byteAt hex (value >>> 4).toNat)
    body := put body (head.size + 2*i + 1) (byteAt hex (value &&& 15).toNat)
  return tail.copySlice 0 body stop tail.size

/-- A native locked allocation, wiped and unlocked by its finalizer. -/
opaque Key : Type := Unit

/-- Consumes the scalar bytes in place, including on failure. Error 1 is a scalar out of range, and
    error 2 a failed allocation or lock, or bytes that something else still holds. -/
@[extern "btc_policy_node_key_load"]
opaque loadKey (scalar : @& ByteArray) : BaseIO (Except Nat Key) := pure (.error 1)

@[extern "btc_policy_node_key_generate"]
opaque generateKey : BaseIO (Option Key) := pure none

@[extern "btc_policy_node_key_public"]
opaque publicKey (key : @& Key) : BaseIO (Option ByteArray) := pure none

/-- `MAN-16`: puts BIP-32's child key under the public `tweak` in the place of the key, in its own
    locked memory. `false` for a child BIP-32 declares invalid; the key is then wiped and unusable. -/
@[extern "btc_policy_node_key_advance"]
opaque advanceKey (key : @& Key) (tweak : @& ByteArray) : BaseIO Bool := pure false

/-- RFC 6979 ECDSA, low-S DER. The caller adds the SIGHASH_ALL byte. -/
@[extern "btc_policy_node_key_sign"]
opaque signDigest (key : @& Key) (digest : @& ByteArray) : BaseIO (Option ByteArray) := pure none

@[extern "btc_policy_node_sign_share"]
opaque signShare (key : @& Key) (digest : @& ByteArray) : Option (List UInt8) := none

@[extern "btc_policy_node_verify_share"]
opaque verifyShare (key digest : @& ByteArray) (signature : @& List UInt8) : Bool := false

inductive SignatureVerdict where
  | valid
  | invalidDer
  | invalidSignature
  deriving BEq

@[extern "btc_policy_node_verify_signature"]
private opaque verifySignatureNative (key der digest : @& ByteArray) : BaseIO UInt8 := pure 2

/-- WIR-6 verification on a native stack that is wiped before returning. -/
def verifySignature (key der digest : @& ByteArray) : BaseIO SignatureVerdict := do
  return match ← verifySignatureNative key der digest with
  | 0 => .valid
  | 1 => .invalidDer
  | _ => .invalidSignature

@[extern "btc_policy_node_verify_compact"]
opaque verifyCompact (key digest signature : @& ByteArray) : Bool := false

@[extern "btc_policy_node_key_channel"]
opaque channelKey (key : @& Key) : BaseIO (Option Key) := pure none

@[extern "btc_policy_node_random_bytes"]
opaque randomBytes (count : UInt32) : BaseIO (Option ByteArray) := pure none

/-- The guardian's two PIN slots, each a 16-byte salt, a 32-byte verifier and a role mask, in one
    native locked allocation (`MAN-21`). Its finalizer, `wipeSlots` and the process's exit handler
    wipe it. Nothing here hands out a verifier or a mask. -/
opaque SlotStore : Type := Unit

@[extern "btc_policy_node_slots_create"]
opaque createSlots : BaseIO (Option SlotStore) := pure none

/-- Fills the empty slot `index` (0 or 1) with copies of the salt and the verifier. The caller
    wipes its own arrays. `false` for a filled slot or a wrong size. -/
@[extern "btc_policy_node_slots_put"]
opaque putSlot (store : @& SlotStore) (index : UInt8) (salt verifier : @& ByteArray) (mask : UInt8) :
    BaseIO Bool := pure false

/-- A new array holding the slot's salt, which the caller wipes. -/
@[extern "btc_policy_node_slots_salt"]
opaque slotSalt (store : @& SlotStore) (index : UInt8) : BaseIO ByteArray := pure .empty

/-- One reading against the locked slot. The high byte is `0xff` on a full verifier match and
    0 otherwise. The low byte is the first byte of `roleDigest` under the slot's role mask. -/
@[extern "btc_policy_node_slots_read"]
opaque readSlot (store : @& SlotStore) (index : UInt8) (verifier roleDigest : @& ByteArray) :
    BaseIO UInt16 := pure 0

/-- Whether `bytes` repeats either slot's verifier. -/
@[extern "btc_policy_node_slots_holds"]
opaque slotsHold (store : @& SlotStore) (bytes : @& ByteArray) : BaseIO Bool := pure false

/-- Empties both slots now, as the guardian does when it stops. -/
@[extern "btc_policy_node_slots_wipe"]
opaque wipeSlots (store : @& SlotStore) : BaseIO Unit := pure ()

/-- Creates `path` empty and owner-only from its first moment. It never follows a link and
    never replaces an existing name. -/
@[extern "btc_policy_node_create_private"]
opaque createPrivate (path : @& String) : BaseIO Bool := pure false

/-- Creates `path` owner-only, as `createPrivate` does, and writes the caller's bytes to it with
    no other copy. A file it cannot finish is removed. -/
@[extern "btc_policy_node_write_private"]
opaque writePrivate (path : @& String) (bytes : @& ByteArray)
    (publicArtifact := false) : BaseIO Bool := pure false

/-- A secret file's bytes, with `trim` without surrounding white space, read through locked native memory,
    so that the returned array, which the caller wipes, is the only copy. The opened file must be
    regular and owner-only. Errors: 1 no such file, 2 a link, 3 no regular file, 4 not owner-only,
    5 more than `limit` bytes, 0 any other failure. -/
@[extern "btc_policy_node_read_secret_file"]
opaque readSecretFile (path : @& String) (limit : UInt32) (trim : Bool := true) : BaseIO (Except Nat ByteArray) := pure (.error 0)

private def lowerHexDigit (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)

private def nibble (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87

/-- Lowercase hex of exactly `size` bytes, decoded into one new array. The text is read in place,
    and nothing is allocated unless every character is a lowercase hex digit. -/
def decodeHex (text : @& ByteArray) (size : Nat) : Option ByteArray :=
  if text.size != 2 * size || anyByte text (!lowerHexDigit ·) then none else some <| Id.run do
    let mut out := buffer (text.size / 2)
    for i in [:text.size / 2] do
      out := put out i ((nibble (byteAt text (2 * i)) <<< 4) ||| nibble (byteAt text (2 * i + 1)))
    return out

/-- The bytes as a JSON string, quotes included, escaped as the kit's JSON writer escapes text,
    in one array of its exact size. -/
def quoteJson (bytes : @& ByteArray) : ByteArray := Id.run do
  let width := fun (b : UInt8) => if b == 34 || b == 92 then 2 else if b < 32 then 6 else 1
  let mut size := 2
  for i in [:bytes.size] do
    size := size + width (byteAt bytes i)
  let hex := "0123456789abcdef".toUTF8
  let mut out := put (buffer size) 0 34
  let mut at_ := 1
  for i in [:bytes.size] do
    let b := byteAt bytes i
    if b == 34 || b == 92 then
      out := put (put out at_ 92) (at_ + 1) b
    else if b < 32 then
      out := put (put (put (put (put (put out at_ 92) (at_ + 1) 117) (at_ + 2) 48) (at_ + 3) 48)
        (at_ + 4) (byteAt hex (b >>> 4).toNat)) (at_ + 5) (byteAt hex (b &&& 15).toNat)
    else
      out := put out at_ b
    at_ := at_ + width b
  return put out at_ 34

/-- The parts in one array of their exact size, so that no partial concatenation holding a
    secret part is left behind for the allocator. -/
def joined (parts : List ByteArray) : ByteArray :=
  parts.foldl (fun out part => part.copySlice 0 out out.size part.size)
    (ByteArray.emptyWithCapacity (parts.foldl (· + ·.size) 0))

/-- Standard base64 in one array of its exact size. -/
def base64 (bytes : @& ByteArray) : ByteArray := Id.run do
  let digits := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut out := buffer ((bytes.size + 2) / 3 * 4)
  for i in [:(bytes.size + 2) / 3] do
    let (a, b, c) := (byteAt bytes (3 * i), byteAt bytes (3 * i + 1), byteAt bytes (3 * i + 2))
    let rest := bytes.size - 3 * i
    out := put out (4 * i) (byteAt digits (a >>> 2).toNat)
    out := put out (4 * i + 1) (byteAt digits (((a &&& 3) <<< 4) ||| (b >>> 4)).toNat)
    out := put out (4 * i + 2) (if rest > 1 then byteAt digits (((b &&& 15) <<< 2) ||| (c >>> 6)).toNat else 61)
    out := put out (4 * i + 3) (if rest > 2 then byteAt digits (c &&& 63).toNat else 61)
  return out

@[extern "btc_policy_node_harden_process"]
opaque hardenProcess : BaseIO Bool := pure false

/-- One nonempty line of at most 63 bytes, read with the terminal echo off. The prompt goes to
    standard error once the echo is off. `none` also when it could not be written. -/
@[extern "btc_policy_node_read_secret_line"]
opaque readSecretLine (prompt : @& String) : BaseIO (Option ByteArray) := pure none

/-- Whether the next line of standard input is exactly `expected` and a newline. No byte after the
    newline is read. -/
@[extern "btc_policy_node_confirm_line"]
opaque confirmLine (expected : @& String) : BaseIO Bool := pure false

/-- Two nonempty lines of at most 63 bytes, read with echo off throughout. -/
@[extern "btc_policy_node_read_pin_lines"]
opaque readPinLines : BaseIO (Option (ByteArray × ByteArray)) := pure none

/-- A movable handle to secret bytes held in a separate, locked allocation. -/
opaque Locked : Type := Unit

@[extern "btc_policy_node_lock_bytes"]
opaque lockBytes (bytes : @& ByteArray) : BaseIO (Option Locked) := pure none

@[extern "btc_policy_node_locked_copy"]
private opaque Locked.copy (value : @& Locked) : BaseIO ByteArray := pure .empty

@[extern "btc_policy_node_locked_wipe"]
opaque Locked.wipe (value : @& Locked) : BaseIO Unit := pure ()

@[extern "btc_policy_node_locked_equal"]
opaque Locked.equal (left right : @& Locked) : BaseIO Bool := pure false

@[extern "btc_policy_node_read_locked_line"]
opaque readLockedLine (prompt : @& String) (limit : UInt32) (silent := true) : BaseIO (Option Locked) := pure none

@[extern "btc_policy_node_locked_allocate"]
opaque Locked.allocate (size : UInt32) : BaseIO (Option Locked) := pure none

@[extern "btc_policy_node_locked_view"]
private opaque Locked.view (value : @& Locked) : BaseIO ByteArray := pure .empty

@[extern "btc_policy_node_locked_keep"]
private opaque Locked.keep (value : @& Locked) : BaseIO Unit := pure ()

/-- A read-only view. The callback must consume it before returning and cannot retain it. -/
def Locked.withView (value : Locked) (use : ByteArray → IO α) : IO α := do
  try use (← value.view) finally value.keep

@[extern "btc_policy_node_locked_put"]
opaque Locked.put (value : @& Locked) (offset : UInt32) (byte : UInt8) : BaseIO Unit := pure ()

@[extern "btc_policy_node_locked_copy_from"]
opaque Locked.copyFrom (value : @& Locked) (offset : UInt32) (source : @& ByteArray)
    (start : USize) (size : UInt32) : BaseIO Unit := pure ()

def Locked.appendAt (value : Locked) (offset : Nat) (source : @& ByteArray) : BaseIO Nat := do
  value.copyFrom offset.toUInt32 source 0 source.size.toUInt32
  return offset + source.size

private def jsonWidth (byte : UInt8) : Nat :=
  if byte == 34 || byte == 92 then 2 else if byte < 32 then 6 else 1

def jsonQuotedSize (bytes : @& ByteArray) : Nat := Id.run do
  let mut size := 2
  for i in [:bytes.size] do size := size + jsonWidth (byteAt bytes i)
  return size

/-- Write escaped PIN bytes straight into their final locked frame. -/
def Locked.quoteAt (out : Locked) (start : Nat) (bytes : @& ByteArray) : BaseIO Nat := do
  out.put start.toUInt32 34
  let mut offset := start + 1
  for i in [:bytes.size] do
    let b := byteAt bytes i
    if b == 34 || b == 92 then
      out.put offset.toUInt32 92
      out.put (offset + 1).toUInt32 b
    else if b < 32 then
      let hex := "0123456789abcdef".toUTF8
      discard (out.appendAt offset "\\u00".toUTF8)
      out.put (offset + 4).toUInt32 (byteAt hex (b >>> 4).toNat)
      out.put (offset + 5).toUInt32 (byteAt hex (b &&& 15).toNat)
    else out.put offset.toUInt32 b
    offset := offset + jsonWidth b
  out.put offset.toUInt32 34
  return offset + 1

@[extern "btc_policy_node_pairing_output"]
opaque pairingOutput : BaseIO Bool := pure false

@[extern "btc_policy_node_watch_interrupt"]
opaque watchInterrupt : BaseIO Bool := pure false

@[extern "btc_policy_node_interrupted"]
opaque interrupted : BaseIO Bool := pure false

@[extern "btc_policy_node_read_setup_input"]
opaque readSetupInput (path : @& String) (limit : UInt32) : BaseIO (Option ByteArray) := pure none

def Locked.withBytes (value : Locked) (use : ByteArray → IO α) : IO α := do
  Node.Secret.withBytes (← value.copy) use

/-- A caller that needs to hand the bytes to an exchange that consumes and wipes them. -/
def Locked.forExchange (value : Locked) : BaseIO ByteArray := value.copy

def hexBytes (bytes : @& ByteArray) : ByteArray :=
  frameHex .empty bytes .empty

@[extern "btc_policy_node_path_absent"]
opaque pathAbsent (path : @& String) : BaseIO Bool := pure false

@[extern "btc_policy_node_abort_on_panic"]
opaque abortOnPanic : BaseIO Unit := pure ()

end Node.Secret
