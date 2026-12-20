import Verifier.SHA256

namespace Verifier

private def leftWords : Array Nat := #[
   0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15,
   7,  4, 13,  1, 10,  6, 15,  3, 12,  0,  9,  5,  2, 14, 11,  8,
   3, 10, 14,  4,  9, 15,  8,  1,  2,  7,  0,  6, 13, 11,  5, 12,
   1,  9, 11, 10,  0,  8, 12,  4, 13,  3,  7, 15, 14,  5,  6,  2,
   4,  0,  5,  9,  7, 12,  2, 10, 14,  1,  3,  8, 11,  6, 15, 13]

private def rightWords : Array Nat := #[
   5, 14,  7,  0,  9,  2, 11,  4, 13,  6, 15,  8,  1, 10,  3, 12,
   6, 11,  3,  7,  0, 13,  5, 10, 14, 15,  8, 12,  4,  9,  1,  2,
  15,  5,  1,  3,  7, 14,  6,  9, 11,  8, 12,  2, 10,  0,  4, 13,
   8,  6,  4,  1,  3, 11, 15,  0,  5, 12,  2, 13,  9,  7, 10, 14,
  12, 15, 10,  4,  1,  5,  8,  7,  6,  2, 13, 14,  0,  3,  9, 11]

private def leftRotations : Array UInt32 := #[
  11, 14, 15, 12,  5,  8,  7,  9, 11, 13, 14, 15,  6,  7,  9,  8,
   7,  6,  8, 13, 11,  9,  7, 15,  7, 12, 15,  9, 11,  7, 13, 12,
  11, 13,  6,  7, 14,  9, 13, 15, 14,  8, 13,  6,  5, 12,  7,  5,
  11, 12, 14, 15, 14, 15,  9,  8,  9, 14,  5,  6,  8,  6,  5, 12,
   9, 15,  5, 11,  6,  8, 13, 12,  5, 12, 13, 14, 11,  8,  5,  6]

private def rightRotations : Array UInt32 := #[
   8,  9,  9, 11, 13, 15, 15,  5,  7,  7,  8, 11, 14, 14, 12,  6,
   9, 13, 15,  7, 12,  8,  9, 11,  7,  7, 12,  7,  6, 15, 13, 11,
   9,  7, 15, 11,  8,  6,  6, 14, 12, 13,  5, 14, 13, 13,  7,  5,
  15,  5,  8, 11, 14, 14,  6, 14,  6,  9, 12,  9, 12,  5, 15,  8,
   8,  5, 12,  9, 12,  5, 14,  6,  8, 13,  6,  5, 15, 13, 11, 11]

private def leftConstants : Array UInt32 := #[0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]
private def rightConstants : Array UInt32 := #[0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0]

private structure RipemdState where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

private def initialState : RipemdState :=
  ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

@[inline] private def rotateLeft (x count : UInt32) : UInt32 :=
  (x <<< count) ||| (x >>> (32 - count))

private def mix (round : Nat) (x y z : UInt32) : UInt32 :=
  match round with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| ((~~~x) &&& z)
  | 2 => (x ||| (~~~y)) ^^^ z
  | 3 => (x &&& z) ||| (y &&& (~~~z))
  | _ => x ^^^ (y ||| (~~~z))

@[inline] private def step (s : RipemdState) (round : Nat) (word rotation constant : UInt32) :
    RipemdState :=
  let t := rotateLeft (s.a + mix round s.b s.c s.d + word + constant) rotation + s.e
  ⟨s.e, t, s.b, rotateLeft s.c 10, s.d⟩

private def compress (state : RipemdState) (bytes : ByteArray) (start : Nat) : RipemdState := Id.run do
  let mut words := Array.emptyWithCapacity 16
  for i in [:16] do
    let offset := start + i * 4
    let byte := fun index => if h : index < bytes.size then bytes[index].toUInt32 else 0
    words := words.push (byte offset ||| (byte (offset + 1) <<< 8) |||
      (byte (offset + 2) <<< 16) ||| (byte (offset + 3) <<< 24))
  let mut left := state
  let mut right := state
  for i in [:80] do
    let round := i / 16
    left := step left round (words.getD (leftWords.getD i 0) 0) (leftRotations.getD i 0) (leftConstants.getD round 0)
    right := step right (4 - round) (words.getD (rightWords.getD i 0) 0) (rightRotations.getD i 0) (rightConstants.getD round 0)
  return ⟨state.b + left.c + right.d, state.c + left.d + right.e, state.d + left.e + right.a,
          state.e + left.a + right.b, state.a + left.b + right.c⟩

private def padTail (message : ByteArray) (start : Nat) : ByteArray := Id.run do
  let mut tail := (message.extract start message.size).push 0x80
  for _ in [:(64 + 55 - message.size % 64) % 64] do
    tail := tail.push 0
  let bitLength := message.size.toUInt64 * 8
  for i in [:8] do
    tail := tail.push ((bitLength >>> (i * 8).toUInt64).toUInt8)
  return tail

/-- RIPEMD-160 for public byte strings. -/
def ripemd160 (message : ByteArray) : ByteArray := Id.run do
  let blocks := message.size / 64
  let mut state := initialState
  for block in [:blocks] do
    state := compress state message (block * 64)
  let tail := padTail message (blocks * 64)
  for block in [:tail.size / 64] do
    state := compress state tail (block * 64)
  let mut digest := ByteArray.emptyWithCapacity 20
  for word in #[state.a, state.b, state.c, state.d, state.e] do
    for i in [:4] do
      digest := digest.push ((word >>> (i * 8).toUInt32).toUInt8)
  return digest

/-- The Bitcoin HASH160 construction. -/
def hash160 (message : ByteArray) : ByteArray := ripemd160 (sha256 message)

end Verifier
