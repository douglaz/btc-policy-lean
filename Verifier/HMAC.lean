import Verifier.SHA512

namespace Verifier

private def padded (key suffix : @& ByteArray) (pad : UInt8) : ByteArray := Id.run do
  let mut input := ByteArray.emptyWithCapacity (128 + suffix.size)
  for i in [:128] do
    let byte := if h : i < key.size then key[i] else 0
    input := input.push (byte ^^^ pad)
  return suffix.copySlice 0 input 128 suffix.size

/-- RFC 2104 HMAC with a full SHA-512 output. The keyed caller clears all
    intermediate buffers and keeps ownership of the input and result. -/
@[inline] def hmacSha512WithBuffers [Monad m] (key message : @& ByteArray)
    (withBuffer : {α : Type} → ByteArray → (ByteArray → m α) → m α) : m ByteArray := do
  let mac := fun block => do
    let digest ← withBuffer (padded block message 0x36) fun input => sha512WithBuffers input withBuffer
    withBuffer digest fun digest =>
      withBuffer (padded block digest 0x5c) fun outer => sha512WithBuffers outer withBuffer
  if key.size > 128 then withBuffer (← sha512WithBuffers key withBuffer) mac
  else mac key

def hmacSha512 (key message : ByteArray) : ByteArray :=
  Id.run (hmacSha512WithBuffers key message (fun bytes use => use bytes))

end Verifier
