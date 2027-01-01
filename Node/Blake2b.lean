import Node.Secret

namespace Node.Blake2b

open Node.Secret (buffer)

@[inline] def rotate (word count : UInt64) : UInt64 :=
  word >>> count ||| word <<< (64 - count)

private theorem byteIndex (bytes : ByteArray) (offset : USize) (index : Nat)
    (fits : offset.toNat + 7 < bytes.size) (within : index ≤ 7) :
    (offset + index.toUSize).toNat < bytes.size := by
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt_32 (by omega)]
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)

private theorem wordFits (bytes : ByteArray) (offset : USize)
    (before : offset ≤ bytes.usize) (space : USize.ofNat 8 ≤ bytes.usize - offset) :
    offset.toNat + 7 < bytes.size := by
  have bound := USize.le_iff_toNat_le.mp space
  rw [USize.toNat_sub_of_le _ _ before] at bound
  rw [USize.toNat_ofNat_of_lt_32 (n := 8) (by decide)] at bound
  have smaller : bytes.usize.toNat ≤ bytes.size := by
    rw [ByteArray.usize, Nat.toUSize_eq, USize.toNat_ofNat']
    exact Nat.mod_le ..
  omega

@[inline] private def readByte (bytes : @& ByteArray) (offset : USize) (index : Nat)
    (fits : offset.toNat + 7 < bytes.size) (within : index ≤ 7) : UInt64 :=
  (bytes.uget (offset + index.toUSize) (byteIndex bytes offset index fits within)).toUInt64

/-- Read one little-endian word after checking the available bytes. -/
@[inline] def wordAt (bytes : @& ByteArray) (offset : USize) : UInt64 :=
  if before : offset ≤ bytes.usize then
    if space : USize.ofNat 8 ≤ bytes.usize - offset then
      have fits := wordFits bytes offset before space
      readByte bytes offset 0 fits (by decide) |||
        (readByte bytes offset 1 fits (by decide) <<< 8) |||
        (readByte bytes offset 2 fits (by decide) <<< 16) |||
        (readByte bytes offset 3 fits (by decide) <<< 24) |||
        (readByte bytes offset 4 fits (by decide) <<< 32) |||
        (readByte bytes offset 5 fits (by decide) <<< 40) |||
        (readByte bytes offset 6 fits (by decide) <<< 48) |||
        (readByte bytes offset 7 fits (by decide) <<< 56)
    else 0
  else 0

@[inline] private def writeByte (bytes : ByteArray) (offset : USize) (index : Nat) (v : UInt8)
    (fits : offset.toNat + 7 < bytes.size) (within : index ≤ 7) : ByteArray :=
  bytes.uset (offset + index.toUSize) v (byteIndex bytes offset index fits within)

private theorem sizeWriteByte (bytes : ByteArray) (offset : USize) (index : Nat) (value : UInt8) (fits within) :
    (writeByte bytes offset index value fits within).size = bytes.size := by
  cases bytes
  exact Array.size_uset _

/-- Overwrite one little-endian word in a uniquely owned byte array. -/
@[inline] def putWord (bytes : ByteArray) (offset : USize) (word : UInt64) : ByteArray :=
  if before : offset ≤ bytes.usize then
    if space : USize.ofNat 8 ≤ bytes.usize - offset then
      have fits := wordFits bytes offset before space
      let a := writeByte bytes offset 0 word.toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < a.size := by rw [sizeWriteByte]; exact fits
      let b := writeByte a offset 1 (word >>> 8).toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < b.size := by rw [sizeWriteByte]; exact fits
      let c := writeByte b offset 2 (word >>> 16).toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < c.size := by rw [sizeWriteByte]; exact fits
      let d := writeByte c offset 3 (word >>> 24).toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < d.size := by rw [sizeWriteByte]; exact fits
      let e := writeByte d offset 4 (word >>> 32).toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < e.size := by rw [sizeWriteByte]; exact fits
      let f := writeByte e offset 5 (word >>> 40).toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < f.size := by rw [sizeWriteByte]; exact fits
      let g := writeByte f offset 6 (word >>> 48).toUInt8 fits (by decide)
      have fits : offset.toNat + 7 < g.size := by rw [sizeWriteByte]; exact fits
      writeByte g offset 7 (word >>> 56).toUInt8 fits (by decide)
    else bytes
  else bytes


private def iv : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

private def sigma : Array (Array USize) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

@[inline] private def mix (state : ByteArray) (a b c d : USize) (x y : UInt64) : ByteArray :=
  let va := wordAt state a + wordAt state b + x
  let vd := rotate (wordAt state d ^^^ va) 32
  let vc := wordAt state c + vd
  let vb := rotate (wordAt state b ^^^ vc) 24
  let va := va + vb + y
  let vd := rotate (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotate (vb ^^^ vc) 63
  let state := putWord state a va
  let state := putWord state b vb
  let state := putWord state c vc
  putWord state d vd

/-- The first 64 bytes hold h; the remaining 128 hold the round state v. -/
private def compress (state : ByteArray) (input : @& ByteArray) (offset : USize)
    (count : UInt64) (last : Bool) : ByteArray := Id.run do
  let mut state := state
  for i in [:8] do
    let index := i.toUSize * 8
    let h := wordAt state index
    let v := iv[i]?.getD 0
    state := putWord state (64 + index) h
    state := putWord state (128 + index) v
  state := putWord state 160 (wordAt state 160 ^^^ count)
  if last then
    state := putWord state 176 (~~~wordAt state 176)
  for round in [:12] do
    let order := sigma[round % 10]?.getD #[]
    let message := fun i => wordAt input (offset + 8 * (order[i]?.getD 0))
    state := mix state 64 96 128 160 (message 0) (message 1)
    state := mix state 72 104 136 168 (message 2) (message 3)
    state := mix state 80 112 144 176 (message 4) (message 5)
    state := mix state 88 120 152 184 (message 6) (message 7)
    state := mix state 64 104 144 184 (message 8) (message 9)
    state := mix state 72 112 152 160 (message 10) (message 11)
    state := mix state 80 120 128 168 (message 12) (message 13)
    state := mix state 88 96 136 176 (message 14) (message 15)
  for i in [:8] do
    let index := i.toUSize * 8
    let value := wordAt state index ^^^ wordAt state (64 + index) ^^^ wordAt state (128 + index)
    state := putWord state index value
  return state

/-- Unkeyed RFC 7693 BLAKE2b, with a digest of 1–64 bytes and a wiped workspace.
    The byte count fits the low 64 bits of BLAKE2b's counter on this runtime. -/
def withDigest (input : @& ByteArray) (length : Nat) (use : ByteArray → IO α)
    (lockTail := false) : IO α := do
  if length == 0 || length > 64 then throw (IO.userError "BLAKE2b digest length out of range")
  let mut state := buffer 192
  for i in [:8] do
    state := putWord state (8 * i.toUSize) (iv[i]?.getD 0)
  state := putWord state 0 (wordAt state 0 ^^^ (0x01010000 + length.toUInt64))
  let whole := (input.size - 1) / 128
  for i in [:whole] do
    state := compress state input (128 * i.toUSize) (128 * (i + 1).toUInt64) false
  let offset := whole * 128
  let remaining := input.size - offset
  let finalState ← if lockTail then do
      let some tail ← Secret.Locked.allocate 128
        | throw (IO.userError "could not lock the BLAKE2b input")
      try
        tail.copyFrom 0 input offset.toUInt32 remaining.toUInt32
        tail.withView fun bytes => pure (compress state bytes 0 input.size.toUInt64 true)
      finally tail.wipe
    else do
      let tail := input.copySlice offset (buffer 128) 0 remaining
      try pure (compress state tail 0 input.size.toUInt64 true)
      finally Secret.wipe tail
  try Secret.withBytes (finalState.extract 0 length) use
  finally Secret.wipe finalState

end Node.Blake2b
