import Node.Secret

namespace Node.TaggedHash

open Node.Secret (buffer put byteAt)

private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def initialWords : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] private def rotate (word count : UInt32) : UInt32 :=
  (word >>> count) ||| (word <<< (32 - count))

@[inline] private def wordAt (bytes : @& ByteArray) (offset : Nat) : UInt32 :=
  (byteAt bytes offset).toUInt32 <<< 24 ||| (byteAt bytes (offset + 1)).toUInt32 <<< 16 |||
    (byteAt bytes (offset + 2)).toUInt32 <<< 8 ||| (byteAt bytes (offset + 3)).toUInt32

@[inline] private def putWord (bytes : ByteArray) (offset : Nat) (word : UInt32) : ByteArray :=
  let bytes := put bytes offset (word >>> 24).toUInt8
  let bytes := put bytes (offset + 1) (word >>> 16).toUInt8
  let bytes := put bytes (offset + 2) (word >>> 8).toUInt8
  put bytes (offset + 3) word.toUInt8

/-- The chaining state and the 16-word rolling schedule share one 96-byte
    allocation. Round variables travel as unboxed words through the loop. -/
private def rounds (left : Nat) (workspace : ByteArray)
    (a b c d e f g h : UInt32) : ByteArray :=
  match left with
  | 0 =>
    let workspace := putWord workspace 0 (wordAt workspace 0 + a)
    let workspace := putWord workspace 4 (wordAt workspace 4 + b)
    let workspace := putWord workspace 8 (wordAt workspace 8 + c)
    let workspace := putWord workspace 12 (wordAt workspace 12 + d)
    let workspace := putWord workspace 16 (wordAt workspace 16 + e)
    let workspace := putWord workspace 20 (wordAt workspace 20 + f)
    let workspace := putWord workspace 24 (wordAt workspace 24 + g)
    putWord workspace 28 (wordAt workspace 28 + h)
  | next + 1 =>
    let i := 63 - next
    let slot := fun j => 32 + 4 * (j % 16)
    let word :=
      if i < 16 then wordAt workspace (slot i)
      else
        let x := wordAt workspace (slot (i - 15))
        let y := wordAt workspace (slot (i - 2))
        let s₀ := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
        let s₁ := rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)
        wordAt workspace (slot i) + s₀ + wordAt workspace (slot (i - 7)) + s₁
    let workspace := putWord workspace (slot i) word
    let s₁ := rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25
    let choose := (e &&& f) ^^^ ((~~~e) &&& g)
    let t₁ := h + s₁ + choose + roundConstants[i]?.getD 0 + word
    let s₀ := rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    rounds next workspace (t₁ + s₀ + majority) a b c (d + t₁) e f g

private def compress (workspace : ByteArray) (source : @& ByteArray) (offset : Nat) : ByteArray := Id.run do
  let mut state := workspace
  for i in [:16] do
    state := putWord state (32 + i * 4) (wordAt source (offset + i * 4))
  return rounds 64 state (wordAt state 0) (wordAt state 4) (wordAt state 8) (wordAt state 12)
    (wordAt state 16) (wordAt state 20) (wordAt state 24) (wordAt state 28)

private def padding (message : @& ByteArray) (prefixSize : Nat) : ByteArray := Id.run do
  let tail := message.size % 64
  let bytes := message.copySlice (message.size - tail) (buffer (if tail < 56 then 64 else 128)) 0 tail
  let mut bytes := put bytes tail 0x80
  let bits := (message.size.toUInt64 + prefixSize.toUInt64) * 8
  for i in [:8] do
    bytes := put bytes (bytes.size - 8 + i) (bits >>> ((7 - i) * 8).toUInt64).toUInt8
  return bytes

private def hash (tagBlock message : @& ByteArray) (use : ByteArray → IO α) : IO α := do
  let pad := padding message tagBlock.size
  let mut state := buffer 96
  for i in [:8] do
    state := putWord state (i * 4) (initialWords[i]?.getD 0)
  if tagBlock.size == 64 then
    state := compress state tagBlock 0
  for i in [:message.size / 64] do
    state := compress state message (i * 64)
  for i in [:pad.size / 64] do
    state := compress state pad (i * 64)
  Secret.wipe pad
  -- Run the consumer while the workspace still exists. A pure local binding
  -- would not order an extraction before an effect that wipes its source.
  try Secret.withBytes (state.extract 0 32) use
  finally Secret.wipe state

/-- FIPS 180-4 SHA-256 with a scoped digest and a wiped workspace. -/
def withSha256 (message : @& ByteArray) (use : ByteArray → IO α) : IO α :=
  hash ByteArray.empty message use

/-- WIR-19 hashes the two copies of the public tag digest as the first block,
    then reads whole message blocks in place. Only the tail needs a copy. -/
def withTaggedHash (tag : String) (message : @& ByteArray) (use : ByteArray → IO α) : IO α :=
  withSha256 tag.toUTF8 fun tagDigest =>
    Secret.withBytes (tagDigest ++ tagDigest) fun tagBlock => hash tagBlock message use

end Node.TaggedHash
