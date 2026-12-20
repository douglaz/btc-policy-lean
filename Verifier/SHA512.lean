namespace Verifier

private def roundConstants : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

private structure Sha512State where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64

private def initialState : Sha512State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

@[inline] private def rotateRight (x count : UInt64) : UInt64 :=
  (x >>> count) ||| (x <<< (64 - count))

private def readWord (bytes : @& ByteArray) (start : Nat) : UInt64 := Id.run do
  let mut word : UInt64 := 0
  for i in [:8] do
    let offset := start + i
    let byte := if h : offset < bytes.size then bytes[offset].toUInt64 else 0
    word := (word <<< 8) ||| byte
  return word

private def schedule (bytes : @& ByteArray) (start : Nat) : ByteArray := Id.run do
  let mut words := bytes.copySlice start (ByteArray.emptyWithCapacity 640) 0 128
  for i in [16:80] do
    let x := readWord words ((i - 15) * 8)
    let y := readWord words ((i - 2) * 8)
    let s0 := rotateRight x 1 ^^^ rotateRight x 8 ^^^ (x >>> 7)
    let s1 := rotateRight y 19 ^^^ rotateRight y 61 ^^^ (y >>> 6)
    let next := readWord words ((i - 16) * 8) + s0 + readWord words ((i - 7) * 8) + s1
    for j in [:8] do
      words := words.push ((next >>> ((7 - j) * 8).toUInt64).toUInt8)
  return words

private def compress (state : Sha512State) (words : @& ByteArray) : Sha512State := Id.run do
  let mut s := state
  for i in [:80] do
    let s1 := rotateRight s.e 14 ^^^ rotateRight s.e 18 ^^^ rotateRight s.e 41
    let choose := (s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)
    let t1 := s.h + s1 + choose + roundConstants.getD i 0 + readWord words (i * 8)
    let s0 := rotateRight s.a 28 ^^^ rotateRight s.a 34 ^^^ rotateRight s.a 39
    let majority := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
    let t2 := s0 + majority
    s := ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩
  return ⟨state.a + s.a, state.b + s.b, state.c + s.c, state.d + s.d,
          state.e + s.e, state.f + s.f, state.g + s.g, state.h + s.h⟩

private def padTail (message : @& ByteArray) (start : Nat) : ByteArray := Id.run do
  let rest := message.size - start
  let zeros := (128 + 111 - rest) % 128
  let mut tail := (message.copySlice start (ByteArray.emptyWithCapacity (rest + zeros + 17)) 0 rest).push 0x80
  for _ in [:zeros] do
    tail := tail.push 0
  let bitLength := message.size * 8
  for i in [:16] do
    tail := tail.push ((bitLength >>> ((15 - i) * 8)).toUInt8)
  return tail

/-- FIPS 180-4 SHA-512. The keyed caller clears each internal byte buffer
    after its last use. The input and returned digest belong to the caller. -/
@[inline] def sha512WithBuffers [Monad m] (message : @& ByteArray)
    (withBuffer : {α : Type} → ByteArray → (ByteArray → m α) → m α) :
    m ByteArray := do
  let blocks := message.size / 128
  let mut state := initialState
  for block in [:blocks] do
    state ← withBuffer (schedule message (block * 128)) fun words => pure (compress state words)
  state ← withBuffer (padTail message (blocks * 128)) fun tail => do
    let mut state := state
    for block in [:tail.size / 128] do
      state ← withBuffer (schedule tail (block * 128)) fun words => pure (compress state words)
    return state
  let mut digest := ByteArray.emptyWithCapacity 64
  for i in [:64] do
    let word := match i / 8 with
      | 0 => state.a | 1 => state.b | 2 => state.c | 3 => state.d
      | 4 => state.e | 5 => state.f | 6 => state.g | _ => state.h
    digest := digest.push ((word >>> ((7 - i % 8) * 8).toUInt64).toUInt8)
  return digest

/-- FIPS 180-4 SHA-512 for public byte strings. -/
def sha512 (message : ByteArray) : ByteArray :=
  Id.run (sha512WithBuffers message (fun bytes use => use bytes))

end Verifier
