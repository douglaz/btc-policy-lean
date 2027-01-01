import Node.Blake2b

namespace Node.Argon2

open Node.Blake2b (wordAt putWord rotate)
open Node.Secret (buffer put)

structure Params where
  version : UInt32 := 0x13
  passes : UInt32
  memoryKiB : UInt32
  lanes : UInt32
  outputBytes : UInt32 := 32
  deriving Repr, BEq

private def put32 (bytes : ByteArray) (offset : Nat) (value : UInt32) : ByteArray :=
  let bytes := put bytes offset value.toUInt8
  let bytes := put bytes (offset + 1) (value >>> 8).toUInt8
  let bytes := put bytes (offset + 2) (value >>> 16).toUInt8
  put bytes (offset + 3) (value >>> 24).toUInt8

private def initialHeader (p : Params) (input : ByteArray) : ByteArray := Id.run do
  let input := put32 input 0 p.lanes
  let input := put32 input 4 p.outputBytes
  let input := put32 input 8 p.memoryKiB
  let input := put32 input 12 p.passes
  let input := put32 input 16 p.version
  return put32 input 20 2

private def initialInput (p : Params) (password salt secret associated : @& ByteArray) :
    ByteArray := Id.run do
  let mut input := initialHeader p (buffer (40 + password.size + salt.size + secret.size + associated.size))
  let mut offset := 24
  for bytes in [password, salt, secret, associated] do
    input := put32 input offset bytes.size.toUInt32
    input := bytes.copySlice 0 input (offset + 4) bytes.size
    offset := offset + 4 + bytes.size
  return input

private def withLockedInitial (p : Params) (password salt secret associated : @& ByteArray)
    (use : ByteArray → BaseIO Unit → IO α) : IO α := do
  let size := 40 + password.size + salt.size + secret.size + associated.size
  let some input ← Secret.Locked.allocate size.toUInt32
    | throw (IO.userError "could not lock the Argon2id input")
  try
    let mut offset ← input.appendAt 0 (initialHeader p (buffer 24))
    for bytes in [password, salt, secret, associated] do
      offset ← input.appendAt offset (put32 (buffer 4) 0 bytes.size.toUInt32)
      offset ← input.appendAt offset bytes
    input.withView fun bytes => use bytes input.wipe
  finally input.wipe

/-- Long-output part of RFC 9106 H'. Each intermediate digest is scoped and wiped. -/
private def extend (steps remaining offset : Nat) (digest : @& ByteArray)
    (dest : ByteArray) (destOffset : Nat) : IO ByteArray := do
  match steps with
  | 0 =>
    pure (digest.copySlice 0 dest (destOffset + offset) remaining)
  | steps + 1 =>
    let dest := digest.copySlice 0 dest (destOffset + offset) 32
    let remaining := remaining - 32
    Blake2b.withDigest digest (min 64 remaining) fun next =>
      extend steps remaining (offset + 32) next dest destOffset

/-- RFC 9106 H', writing into the caller's final-size buffer. -/
private def expand (input : @& ByteArray) (length : Nat) (dest : ByteArray)
    (offset : Nat) : IO ByteArray := do
  let preimage := put32 (buffer (4 + input.size)) 0 length.toUInt32
  let preimage := input.copySlice 0 preimage 4 input.size
  let result ←
    if length ≤ 64 then
      try Blake2b.withDigest preimage length fun digest =>
        pure (digest.copySlice 0 dest offset length)
      finally Secret.wipe preimage
    else
      Blake2b.withDigest preimage 64 fun first => do
        Secret.wipe preimage
        extend ((length - 33) / 32) length 0 first dest offset
  return result

/-- Fixed 1024-byte Argon2 block carrying its static size proof. -/
private abbrev Block := { b : ByteArray // b.size = 1024 }

private theorem sizeUsetByte (b : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < b.size) :
    (b.uset i v h).size = b.size := by
  cases b
  exact Array.size_uset _

private theorem constIndexLt (b : ByteArray) (h : b.size = 1024) (idx : Nat) (hlt : idx < 1024) :
    idx.toUSize.toNat < b.size := by
  rw [h, USize.toNat_ofNat_of_lt_32 (by omega)]
  exact hlt

private theorem ltOfLtUSize {n : Nat} (i nU : USize) (hn : nU.toNat = n) (h : i < nU) :
    i.toNat < n := by
  rw [← hn]
  exact USize.lt_iff_toNat_lt.mp h

private def pushZeros (b : ByteArray) : (n : Nat) → { r : ByteArray // r.size = b.size + n }
  | 0 => ⟨b, by simp⟩
  | n + 1 =>
    let b' := b.push 0
    have hb' : b'.size = b.size + 1 := ByteArray.size_push
    let ⟨r, hr⟩ := pushZeros b' n
    ⟨r, by omega⟩

/-- Public all-zero block used as a non-secret placeholder before pass 0 populates a slot
    and while a matrix block is moved out for in-place mutation. -/
private def zeroBlock : Block :=
  let ⟨b, hb⟩ := pushZeros (ByteArray.emptyWithCapacity 1024) 1024
  ⟨b, by
    have h0 : (ByteArray.emptyWithCapacity 1024).size = 0 := by rfl
    omega⟩

@[always_inline] private def getByte (b : @& ByteArray) (h : b.size = 1024) (idx : Nat)
    (hlt : idx < 1024) : UInt64 :=
  (b.uget idx.toUSize (constIndexLt b h idx hlt)).toUInt64

@[always_inline] private def getWord (b : @& ByteArray) (h : b.size = 1024) (off : Nat)
    (hlt : off + 7 < 1024) : UInt64 :=
  getByte b h off (by omega) |||
    (getByte b h (off + 1) (by omega) <<< 8) |||
    (getByte b h (off + 2) (by omega) <<< 16) |||
    (getByte b h (off + 3) (by omega) <<< 24) |||
    (getByte b h (off + 4) (by omega) <<< 32) |||
    (getByte b h (off + 5) (by omega) <<< 40) |||
    (getByte b h (off + 6) (by omega) <<< 48) |||
    (getByte b h (off + 7) (by omega) <<< 56)

@[always_inline] private def setByte (b : ByteArray) (h : b.size = 1024) (idx : Nat) (v : UInt8)
    (hlt : idx < 1024) (k : (b : ByteArray) → b.size = 1024 → α) : α :=
  k (b.uset idx.toUSize v (constIndexLt b h idx hlt)) (by rw [sizeUsetByte, h])

@[always_inline] private def setWord (b : ByteArray) (h : b.size = 1024) (off : Nat) (w : UInt64)
    (hlt : off + 7 < 1024) (k : (b : ByteArray) → b.size = 1024 → α) : α :=
  setByte b h off w.toUInt8 (by omega) fun b h =>
  setByte b h (off + 1) (w >>> 8).toUInt8 (by omega) fun b h =>
  setByte b h (off + 2) (w >>> 16).toUInt8 (by omega) fun b h =>
  setByte b h (off + 3) (w >>> 24).toUInt8 (by omega) fun b h =>
  setByte b h (off + 4) (w >>> 32).toUInt8 (by omega) fun b h =>
  setByte b h (off + 5) (w >>> 40).toUInt8 (by omega) fun b h =>
  setByte b h (off + 6) (w >>> 48).toUInt8 (by omega) fun b h =>
  setByte b h (off + 7) (w >>> 56).toUInt8 (by omega) k

@[inline] private def blamka (x y : UInt64) : UInt64 :=
  let low := (x &&& 0xffffffff) * (y &&& 0xffffffff)
  x + y + (low <<< 1)

/-- Keep the quarter-round words unboxed through the inlined continuation. -/
@[always_inline] private def mixWords (a b c d : UInt64)
    (use : UInt64 → UInt64 → UInt64 → UInt64 → α) : α :=
  let a := blamka a b
  let d := rotate (d ^^^ a) 32
  let c := blamka c d
  let b := rotate (b ^^^ c) 24
  let a := blamka a b
  let d := rotate (d ^^^ a) 16
  let c := blamka c d
  let b := rotate (b ^^^ c) 63
  use a b c d

@[always_inline] private def permute16
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64)
    (use : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
           UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) : α :=
  mixWords w0 w4 w8 w12 fun w0 w4 w8 w12 =>
  mixWords w1 w5 w9 w13 fun w1 w5 w9 w13 =>
  mixWords w2 w6 w10 w14 fun w2 w6 w10 w14 =>
  mixWords w3 w7 w11 w15 fun w3 w7 w11 w15 =>
  mixWords w0 w5 w10 w15 fun w0 w5 w10 w15 =>
  mixWords w1 w6 w11 w12 fun w1 w6 w11 w12 =>
  mixWords w2 w7 w8 w13 fun w2 w7 w8 w13 =>
  mixWords w3 w4 w9 w14 fun w3 w4 w9 w14 =>
  use w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15

@[always_inline] private def loadPermuteRow (prev ref : @& ByteArray)
    (hPrev : prev.size = 1024) (hRef : ref.size = 1024) (row : Nat) (hRow : row + 127 < 1024)
    (use : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
           UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) : α :=
  let r0 := getWord prev hPrev (row + 0) (by omega) ^^^ getWord ref hRef (row + 0) (by omega)
  let r1 := getWord prev hPrev (row + 8) (by omega) ^^^ getWord ref hRef (row + 8) (by omega)
  let r2 := getWord prev hPrev (row + 16) (by omega) ^^^ getWord ref hRef (row + 16) (by omega)
  let r3 := getWord prev hPrev (row + 24) (by omega) ^^^ getWord ref hRef (row + 24) (by omega)
  let r4 := getWord prev hPrev (row + 32) (by omega) ^^^ getWord ref hRef (row + 32) (by omega)
  let r5 := getWord prev hPrev (row + 40) (by omega) ^^^ getWord ref hRef (row + 40) (by omega)
  let r6 := getWord prev hPrev (row + 48) (by omega) ^^^ getWord ref hRef (row + 48) (by omega)
  let r7 := getWord prev hPrev (row + 56) (by omega) ^^^ getWord ref hRef (row + 56) (by omega)
  let r8 := getWord prev hPrev (row + 64) (by omega) ^^^ getWord ref hRef (row + 64) (by omega)
  let r9 := getWord prev hPrev (row + 72) (by omega) ^^^ getWord ref hRef (row + 72) (by omega)
  let r10 := getWord prev hPrev (row + 80) (by omega) ^^^ getWord ref hRef (row + 80) (by omega)
  let r11 := getWord prev hPrev (row + 88) (by omega) ^^^ getWord ref hRef (row + 88) (by omega)
  let r12 := getWord prev hPrev (row + 96) (by omega) ^^^ getWord ref hRef (row + 96) (by omega)
  let r13 := getWord prev hPrev (row + 104) (by omega) ^^^ getWord ref hRef (row + 104) (by omega)
  let r14 := getWord prev hPrev (row + 112) (by omega) ^^^ getWord ref hRef (row + 112) (by omega)
  let r15 := getWord prev hPrev (row + 120) (by omega) ^^^ getWord ref hRef (row + 120) (by omega)
  permute16 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 use

@[always_inline] private def loadPermuteRowSingle (src : @& ByteArray)
    (hSrc : src.size = 1024) (row : Nat) (hRow : row + 127 < 1024)
    (use : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
           UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α) : α :=
  let w0 := getWord src hSrc (row + 0) (by omega)
  let w1 := getWord src hSrc (row + 8) (by omega)
  let w2 := getWord src hSrc (row + 16) (by omega)
  let w3 := getWord src hSrc (row + 24) (by omega)
  let w4 := getWord src hSrc (row + 32) (by omega)
  let w5 := getWord src hSrc (row + 40) (by omega)
  let w6 := getWord src hSrc (row + 48) (by omega)
  let w7 := getWord src hSrc (row + 56) (by omega)
  let w8 := getWord src hSrc (row + 64) (by omega)
  let w9 := getWord src hSrc (row + 72) (by omega)
  let w10 := getWord src hSrc (row + 80) (by omega)
  let w11 := getWord src hSrc (row + 88) (by omega)
  let w12 := getWord src hSrc (row + 96) (by omega)
  let w13 := getWord src hSrc (row + 104) (by omega)
  let w14 := getWord src hSrc (row + 112) (by omega)
  let w15 := getWord src hSrc (row + 120) (by omega)
  permute16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 use

@[always_inline] private def finishColSet (prev ref : @& ByteArray) (dest : ByteArray)
    (hPrev : prev.size = 1024) (hRef : ref.size = 1024) (hDest : dest.size = 1024)
    (col : Nat) (hCol : col + 911 < 1024)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64)
    (k : (b : ByteArray) → b.size = 1024 → α) : α :=
  permute16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun
      z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 =>
  let o0 := getWord prev hPrev (col + 0) (by omega) ^^^ getWord ref hRef (col + 0) (by omega) ^^^ z0
  let o1 := getWord prev hPrev (col + 8) (by omega) ^^^ getWord ref hRef (col + 8) (by omega) ^^^ z1
  let o2 := getWord prev hPrev (col + 128) (by omega) ^^^ getWord ref hRef (col + 128) (by omega) ^^^ z2
  let o3 := getWord prev hPrev (col + 136) (by omega) ^^^ getWord ref hRef (col + 136) (by omega) ^^^ z3
  let o4 := getWord prev hPrev (col + 256) (by omega) ^^^ getWord ref hRef (col + 256) (by omega) ^^^ z4
  let o5 := getWord prev hPrev (col + 264) (by omega) ^^^ getWord ref hRef (col + 264) (by omega) ^^^ z5
  let o6 := getWord prev hPrev (col + 384) (by omega) ^^^ getWord ref hRef (col + 384) (by omega) ^^^ z6
  let o7 := getWord prev hPrev (col + 392) (by omega) ^^^ getWord ref hRef (col + 392) (by omega) ^^^ z7
  let o8 := getWord prev hPrev (col + 512) (by omega) ^^^ getWord ref hRef (col + 512) (by omega) ^^^ z8
  let o9 := getWord prev hPrev (col + 520) (by omega) ^^^ getWord ref hRef (col + 520) (by omega) ^^^ z9
  let o10 := getWord prev hPrev (col + 640) (by omega) ^^^ getWord ref hRef (col + 640) (by omega) ^^^ z10
  let o11 := getWord prev hPrev (col + 648) (by omega) ^^^ getWord ref hRef (col + 648) (by omega) ^^^ z11
  let o12 := getWord prev hPrev (col + 768) (by omega) ^^^ getWord ref hRef (col + 768) (by omega) ^^^ z12
  let o13 := getWord prev hPrev (col + 776) (by omega) ^^^ getWord ref hRef (col + 776) (by omega) ^^^ z13
  let o14 := getWord prev hPrev (col + 896) (by omega) ^^^ getWord ref hRef (col + 896) (by omega) ^^^ z14
  let o15 := getWord prev hPrev (col + 904) (by omega) ^^^ getWord ref hRef (col + 904) (by omega) ^^^ z15
  setWord dest hDest (col + 0) o0 (by omega) fun b h =>
  setWord b h (col + 8) o1 (by omega) fun b h =>
  setWord b h (col + 128) o2 (by omega) fun b h =>
  setWord b h (col + 136) o3 (by omega) fun b h =>
  setWord b h (col + 256) o4 (by omega) fun b h =>
  setWord b h (col + 264) o5 (by omega) fun b h =>
  setWord b h (col + 384) o6 (by omega) fun b h =>
  setWord b h (col + 392) o7 (by omega) fun b h =>
  setWord b h (col + 512) o8 (by omega) fun b h =>
  setWord b h (col + 520) o9 (by omega) fun b h =>
  setWord b h (col + 640) o10 (by omega) fun b h =>
  setWord b h (col + 648) o11 (by omega) fun b h =>
  setWord b h (col + 768) o12 (by omega) fun b h =>
  setWord b h (col + 776) o13 (by omega) fun b h =>
  setWord b h (col + 896) o14 (by omega) fun b h =>
  setWord b h (col + 904) o15 (by omega) k

@[always_inline] private def finishColXor (prev ref : @& ByteArray) (dest : ByteArray)
    (hPrev : prev.size = 1024) (hRef : ref.size = 1024) (hDest : dest.size = 1024)
    (col : Nat) (hCol : col + 911 < 1024)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64)
    (k : (b : ByteArray) → b.size = 1024 → α) : α :=
  permute16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun
      z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 =>
  let o0 := getWord prev hPrev (col + 0) (by omega) ^^^ getWord ref hRef (col + 0) (by omega) ^^^
    getWord dest hDest (col + 0) (by omega) ^^^ z0
  let o1 := getWord prev hPrev (col + 8) (by omega) ^^^ getWord ref hRef (col + 8) (by omega) ^^^
    getWord dest hDest (col + 8) (by omega) ^^^ z1
  let o2 := getWord prev hPrev (col + 128) (by omega) ^^^ getWord ref hRef (col + 128) (by omega) ^^^
    getWord dest hDest (col + 128) (by omega) ^^^ z2
  let o3 := getWord prev hPrev (col + 136) (by omega) ^^^ getWord ref hRef (col + 136) (by omega) ^^^
    getWord dest hDest (col + 136) (by omega) ^^^ z3
  let o4 := getWord prev hPrev (col + 256) (by omega) ^^^ getWord ref hRef (col + 256) (by omega) ^^^
    getWord dest hDest (col + 256) (by omega) ^^^ z4
  let o5 := getWord prev hPrev (col + 264) (by omega) ^^^ getWord ref hRef (col + 264) (by omega) ^^^
    getWord dest hDest (col + 264) (by omega) ^^^ z5
  let o6 := getWord prev hPrev (col + 384) (by omega) ^^^ getWord ref hRef (col + 384) (by omega) ^^^
    getWord dest hDest (col + 384) (by omega) ^^^ z6
  let o7 := getWord prev hPrev (col + 392) (by omega) ^^^ getWord ref hRef (col + 392) (by omega) ^^^
    getWord dest hDest (col + 392) (by omega) ^^^ z7
  let o8 := getWord prev hPrev (col + 512) (by omega) ^^^ getWord ref hRef (col + 512) (by omega) ^^^
    getWord dest hDest (col + 512) (by omega) ^^^ z8
  let o9 := getWord prev hPrev (col + 520) (by omega) ^^^ getWord ref hRef (col + 520) (by omega) ^^^
    getWord dest hDest (col + 520) (by omega) ^^^ z9
  let o10 := getWord prev hPrev (col + 640) (by omega) ^^^ getWord ref hRef (col + 640) (by omega) ^^^
    getWord dest hDest (col + 640) (by omega) ^^^ z10
  let o11 := getWord prev hPrev (col + 648) (by omega) ^^^ getWord ref hRef (col + 648) (by omega) ^^^
    getWord dest hDest (col + 648) (by omega) ^^^ z11
  let o12 := getWord prev hPrev (col + 768) (by omega) ^^^ getWord ref hRef (col + 768) (by omega) ^^^
    getWord dest hDest (col + 768) (by omega) ^^^ z12
  let o13 := getWord prev hPrev (col + 776) (by omega) ^^^ getWord ref hRef (col + 776) (by omega) ^^^
    getWord dest hDest (col + 776) (by omega) ^^^ z13
  let o14 := getWord prev hPrev (col + 896) (by omega) ^^^ getWord ref hRef (col + 896) (by omega) ^^^
    getWord dest hDest (col + 896) (by omega) ^^^ z14
  let o15 := getWord prev hPrev (col + 904) (by omega) ^^^ getWord ref hRef (col + 904) (by omega) ^^^
    getWord dest hDest (col + 904) (by omega) ^^^ z15
  setWord dest hDest (col + 0) o0 (by omega) fun b h =>
  setWord b h (col + 8) o1 (by omega) fun b h =>
  setWord b h (col + 128) o2 (by omega) fun b h =>
  setWord b h (col + 136) o3 (by omega) fun b h =>
  setWord b h (col + 256) o4 (by omega) fun b h =>
  setWord b h (col + 264) o5 (by omega) fun b h =>
  setWord b h (col + 384) o6 (by omega) fun b h =>
  setWord b h (col + 392) o7 (by omega) fun b h =>
  setWord b h (col + 512) o8 (by omega) fun b h =>
  setWord b h (col + 520) o9 (by omega) fun b h =>
  setWord b h (col + 640) o10 (by omega) fun b h =>
  setWord b h (col + 648) o11 (by omega) fun b h =>
  setWord b h (col + 768) o12 (by omega) fun b h =>
  setWord b h (col + 776) o13 (by omega) fun b h =>
  setWord b h (col + 896) o14 (by omega) fun b h =>
  setWord b h (col + 904) o15 (by omega) k

@[always_inline] private def finishColAddr (addr : ByteArray) (hAddr : addr.size = 1024)
    (col : Nat) (hCol : col + 911 < 1024)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64)
    (k : (b : ByteArray) → b.size = 1024 → α) : α :=
  permute16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun
      z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 =>
  let o0 := getWord addr hAddr (col + 0) (by omega) ^^^ z0
  let o1 := getWord addr hAddr (col + 8) (by omega) ^^^ z1
  let o2 := getWord addr hAddr (col + 128) (by omega) ^^^ z2
  let o3 := getWord addr hAddr (col + 136) (by omega) ^^^ z3
  let o4 := getWord addr hAddr (col + 256) (by omega) ^^^ z4
  let o5 := getWord addr hAddr (col + 264) (by omega) ^^^ z5
  let o6 := getWord addr hAddr (col + 384) (by omega) ^^^ z6
  let o7 := getWord addr hAddr (col + 392) (by omega) ^^^ z7
  let o8 := getWord addr hAddr (col + 512) (by omega) ^^^ z8
  let o9 := getWord addr hAddr (col + 520) (by omega) ^^^ z9
  let o10 := getWord addr hAddr (col + 640) (by omega) ^^^ z10
  let o11 := getWord addr hAddr (col + 648) (by omega) ^^^ z11
  let o12 := getWord addr hAddr (col + 768) (by omega) ^^^ z12
  let o13 := getWord addr hAddr (col + 776) (by omega) ^^^ z13
  let o14 := getWord addr hAddr (col + 896) (by omega) ^^^ z14
  let o15 := getWord addr hAddr (col + 904) (by omega) ^^^ z15
  setWord addr hAddr (col + 0) o0 (by omega) fun b h =>
  setWord b h (col + 8) o1 (by omega) fun b h =>
  setWord b h (col + 128) o2 (by omega) fun b h =>
  setWord b h (col + 136) o3 (by omega) fun b h =>
  setWord b h (col + 256) o4 (by omega) fun b h =>
  setWord b h (col + 264) o5 (by omega) fun b h =>
  setWord b h (col + 384) o6 (by omega) fun b h =>
  setWord b h (col + 392) o7 (by omega) fun b h =>
  setWord b h (col + 512) o8 (by omega) fun b h =>
  setWord b h (col + 520) o9 (by omega) fun b h =>
  setWord b h (col + 640) o10 (by omega) fun b h =>
  setWord b h (col + 648) o11 (by omega) fun b h =>
  setWord b h (col + 768) o12 (by omega) fun b h =>
  setWord b h (col + 776) o13 (by omega) fun b h =>
  setWord b h (col + 896) o14 (by omega) fun b h =>
  setWord b h (col + 904) o15 (by omega) k

@[noinline] private def colSet0 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 0 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet1 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 16 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet2 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 32 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet3 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 48 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet4 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 64 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet5 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 80 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet6 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 96 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colSet7 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColSet prev.val ref.val dest.val prev.property ref.property dest.property 112 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor0 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 0 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor1 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 16 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor2 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 32 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor3 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 48 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor4 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 64 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor5 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 80 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor6 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 96 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colXor7 (prev ref : @& Block) (dest : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColXor prev.val ref.val dest.val prev.property ref.property dest.property 112 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

set_option maxRecDepth 100000 in
/-- Block compression for pass 0 (overwrite destination without XORing old contents). -/
@[noinline] private def fillBlockSet (prev ref : @& Block) (dest : Block) : Block :=
  loadPermuteRow prev.val ref.val prev.property ref.property 0 (by decide) fun
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 128 (by decide) fun
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 256 (by decide) fun
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 384 (by decide) fun
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 512 (by decide) fun
      e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 640 (by decide) fun
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 768 (by decide) fun
      g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 896 (by decide) fun
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
  let dest := colSet0 prev ref dest a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1
  let dest := colSet1 prev ref dest a2 a3 b2 b3 c2 c3 d2 d3 e2 e3 f2 f3 g2 g3 h2 h3
  let dest := colSet2 prev ref dest a4 a5 b4 b5 c4 c5 d4 d5 e4 e5 f4 f5 g4 g5 h4 h5
  let dest := colSet3 prev ref dest a6 a7 b6 b7 c6 c7 d6 d7 e6 e7 f6 f7 g6 g7 h6 h7
  let dest := colSet4 prev ref dest a8 a9 b8 b9 c8 c9 d8 d9 e8 e9 f8 f9 g8 g9 h8 h9
  let dest := colSet5 prev ref dest a10 a11 b10 b11 c10 c11 d10 d11 e10 e11 f10 f11 g10 g11 h10 h11
  let dest := colSet6 prev ref dest a12 a13 b12 b13 c12 c13 d12 d13 e12 e13 f12 f13 g12 g13 h12 h13
  colSet7 prev ref dest a14 a15 b14 b15 c14 c15 d14 d15 e14 e15 f14 f15 g14 g15 h14 h15

set_option maxRecDepth 100000 in
/-- Block compression for later passes (XOR new output into existing destination block). -/
@[noinline] private def fillBlockXor (prev ref : @& Block) (dest : Block) : Block :=
  loadPermuteRow prev.val ref.val prev.property ref.property 0 (by decide) fun
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 128 (by decide) fun
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 256 (by decide) fun
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 384 (by decide) fun
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 512 (by decide) fun
      e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 640 (by decide) fun
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 768 (by decide) fun
      g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 =>
  loadPermuteRow prev.val ref.val prev.property ref.property 896 (by decide) fun
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
  let dest := colXor0 prev ref dest a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1
  let dest := colXor1 prev ref dest a2 a3 b2 b3 c2 c3 d2 d3 e2 e3 f2 f3 g2 g3 h2 h3
  let dest := colXor2 prev ref dest a4 a5 b4 b5 c4 c5 d4 d5 e4 e5 f4 f5 g4 g5 h4 h5
  let dest := colXor3 prev ref dest a6 a7 b6 b7 c6 c7 d6 d7 e6 e7 f6 f7 g6 g7 h6 h7
  let dest := colXor4 prev ref dest a8 a9 b8 b9 c8 c9 d8 d9 e8 e9 f8 f9 g8 g9 h8 h9
  let dest := colXor5 prev ref dest a10 a11 b10 b11 c10 c11 d10 d11 e10 e11 f10 f11 g10 g11 h10 h11
  let dest := colXor6 prev ref dest a12 a13 b12 b13 c12 c13 d12 d13 e12 e13 f12 f13 g12 g13 h12 h13
  colXor7 prev ref dest a14 a15 b14 b15 c14 c15 d14 d15 e14 e15 f14 f15 g14 g15 h14 h15

private def zeroTailWords (b : ByteArray) (h : b.size = 1024)
    (off remaining : Nat) (hRange : off + 8 * remaining ≤ 1024) : Block :=
  match remaining with
  | 0 => ⟨b, h⟩
  | rem + 1 =>
    setWord b h off 0 (by omega) fun b h =>
      zeroTailWords b h (off + 8) rem (by omega)

@[noinline] private def colAddr0 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 0 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr1 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 16 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr2 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 32 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr3 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 48 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr4 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 64 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr5 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 80 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr6 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 96 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

@[noinline] private def colAddr7 (addr : Block)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) : Block :=
  finishColAddr addr.val addr.property 112 (by decide)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun b h => ⟨b, h⟩

set_option maxRecDepth 100000 in
private def addressRound (addr : Block) : Block :=
  loadPermuteRowSingle addr.val addr.property 0 (by decide) fun
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
  loadPermuteRowSingle addr.val addr.property 128 (by decide) fun
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
  loadPermuteRowSingle addr.val addr.property 256 (by decide) fun
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
  loadPermuteRowSingle addr.val addr.property 384 (by decide) fun
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
  loadPermuteRowSingle addr.val addr.property 512 (by decide) fun
      e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 =>
  loadPermuteRowSingle addr.val addr.property 640 (by decide) fun
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 =>
  loadPermuteRowSingle addr.val addr.property 768 (by decide) fun
      g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 =>
  loadPermuteRowSingle addr.val addr.property 896 (by decide) fun
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
  let addr := colAddr0 addr a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1
  let addr := colAddr1 addr a2 a3 b2 b3 c2 c3 d2 d3 e2 e3 f2 f3 g2 g3 h2 h3
  let addr := colAddr2 addr a4 a5 b4 b5 c4 c5 d4 d5 e4 e5 f4 f5 g4 g5 h4 h5
  let addr := colAddr3 addr a6 a7 b6 b7 c6 c7 d6 d7 e6 e7 f6 f7 g6 g7 h6 h7
  let addr := colAddr4 addr a8 a9 b8 b9 c8 c9 d8 d9 e8 e9 f8 f9 g8 g9 h8 h9
  let addr := colAddr5 addr a10 a11 b10 b11 c10 c11 d10 d11 e10 e11 f10 f11 g10 g11 h10 h11
  let addr := colAddr6 addr a12 a13 b12 b13 c12 c13 d12 d13 e12 e13 f12 f13 g12 g13 h12 h13
  colAddr7 addr a14 a15 b14 b15 c14 c15 d14 d15 e14 e15 f14 f15 g14 g15 h14 h15

private def addressBlock (addr : Block) (pass lane slice blocks passes counter : USize) : Block :=
  -- The input is seven little-endian words followed by zeros.
  let addr : Block :=
    setWord addr.val addr.property 0 pass.toUInt64 (by decide) fun b h =>
    setWord b h 8 lane.toUInt64 (by decide) fun b h =>
    setWord b h 16 slice.toUInt64 (by decide) fun b h =>
    setWord b h 24 blocks.toUInt64 (by decide) fun b h =>
    setWord b h 32 passes.toUInt64 (by decide) fun b h =>
    setWord b h 40 2 (by decide) fun b h =>
    setWord b h 48 counter.toUInt64 (by decide) fun b h =>
    zeroTailWords b h 56 121 (by decide)
  -- G(0, G(0, input)).
  let addr := addressRound addr
  addressRound addr

@[inline] private def referenceBlock (random : UInt64)
    (singleLane firstSlice : Bool) (lane lanes laneBlocks start baseArea index : USize) : USize :=
  let refLane := if singleLane || firstSlice then lane else (random >>> 32).toUSize % lanes
  let area := if refLane == lane then baseArea + index - 1
    else if index == 0 then baseArea - 1 else baseArea
  let j1 := random &&& 0xffffffff
  let squared := (j1 * j1) >>> 32
  let relative := area - (1 : USize) - ((area.toUInt64 * squared) >>> 32).toUSize
  let pos := start + relative
  let pos := if pos ≥ laneBlocks then pos - laneBlocks else pos
  refLane * laneBlocks + pos

private theorem sizeUsetArr {α : Type} (a : Array α) (i : USize) (v : α) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size :=
  Array.size_uset h

private def fillSegmentLoop {n : Nat} (matrix : Array Block) (hMat : matrix.size = n) (addr : Block)
    (nU : USize) (hNU : nU.toNat = n)
    (pass slice lane lanes laneBlocks laneStart sliceStart totalBlocks passes : USize)
    (start baseArea first : USize)
    (independent firstSlice singleLane xorOld : Bool)
    (index remaining : USize) : { p : Array Block × Block // p.1.size = n } :=
  if hRem : USize.ofNat 1 ≤ remaining then
    let k := sliceStart + index
    let prevIdx := laneStart + (if k == 0 then laneBlocks - 1 else k - 1)
    let destIdx := laneStart + k
    let slot := index &&& USize.ofNat 127
    let addr :=
      if independent && (index == first || slot == 0) then
        addressBlock addr pass lane slice totalBlocks passes ((index >>> 7) + 1)
      else addr
    if hPrev : prevIdx < nU then
      if hDest : destIdx < nU then
        have hPrev' : prevIdx.toNat < matrix.size := by
          rw [hMat]; exact ltOfLtUSize prevIdx nU hNU hPrev
        have hDest' : destIdx.toNat < matrix.size := by
          rw [hMat]; exact ltOfLtUSize destIdx nU hNU hDest
        let prev := matrix.uget prevIdx hPrev'
        let random : UInt64 :=
          if independent then
            wordAt addr.val (slot * USize.ofNat 8)
          else
            getWord prev.val prev.property 0 (by decide)
        let refIdx := referenceBlock random singleLane firstSlice lane lanes laneBlocks
          start baseArea index
        if hRef : refIdx < nU then
          have hRef' : refIdx.toNat < matrix.size := by
            rw [hMat]; exact ltOfLtUSize refIdx nU hNU hRef
          if destIdx != prevIdx && destIdx != refIdx then
            let ref := matrix.uget refIdx hRef'
            -- Move destination block out so its refcount drops to 1 for in-place mutation.
            let dest := matrix.uget destIdx hDest'
            let matrix1 := matrix.uset destIdx zeroBlock hDest'
            have hMat1 : matrix1.size = n := by rw [sizeUsetArr, hMat]
            let dest := if xorOld then fillBlockXor prev ref dest else fillBlockSet prev ref dest
            have hDest1 : destIdx.toNat < matrix1.size := by
              rw [hMat1]; exact ltOfLtUSize destIdx nU hNU hDest
            let matrix2 := matrix1.uset destIdx dest hDest1
            have hMat2 : matrix2.size = n := by rw [sizeUsetArr, hMat1]
            fillSegmentLoop matrix2 hMat2 addr nU hNU pass slice lane lanes laneBlocks laneStart
              sliceStart totalBlocks passes start baseArea first independent firstSlice singleLane
              xorOld (index + USize.ofNat 1) (remaining - USize.ofNat 1)
          else
            fillSegmentLoop matrix hMat addr nU hNU pass slice lane lanes laneBlocks laneStart
              sliceStart totalBlocks passes start baseArea first independent firstSlice singleLane
              xorOld (index + USize.ofNat 1) (remaining - USize.ofNat 1)
        else
          ⟨(matrix, addr), hMat⟩
      else
        ⟨(matrix, addr), hMat⟩
    else
      ⟨(matrix, addr), hMat⟩
  else
    ⟨(matrix, addr), hMat⟩
termination_by remaining.toNat
decreasing_by
  all_goals
    have h1 : 1 ≤ remaining.toNat := by
      have := USize.le_iff_toNat_le.mp hRem
      rw [USize.toNat_ofNat_of_lt_32 (n := 1) (by decide)] at this
      exact this
    rw [USize.toNat_sub_of_le _ _ hRem, USize.toNat_ofNat_of_lt_32 (n := 1) (by decide)]
    omega

private def fillSegment {n : Nat} (matrix : Array Block) (hMat : matrix.size = n) (addr : Block)
    (nU : USize) (hNU : nU.toNat = n) (p : Params)
    (pass slice lane segment : USize) : { p : Array Block × Block // p.1.size = n } :=
  let lanes := p.lanes.toUSize
  let laneBlocks := segment * 4
  let laneStart := lane * laneBlocks
  let sliceStart := slice * segment
  let totalBlocks := lanes * laneBlocks
  let independent := pass == 0 && slice < 2
  let firstSlice := pass == 0 && slice == 0
  let singleLane := lanes == 1
  let first := if firstSlice then USize.ofNat 2 else USize.ofNat 0
  let xorOld := pass != 0 && p.version == 0x13
  let start := if pass == 0 || slice == 3 then 0 else (slice + 1) * segment
  let baseArea := if pass == 0 then slice * segment else laneBlocks - segment
  let remaining := if first ≤ segment then segment - first else 0
  fillSegmentLoop matrix hMat addr nU hNU pass slice lane lanes laneBlocks laneStart sliceStart
    totalBlocks p.passes.toUSize start baseArea first independent firstSlice singleLane xorOld
    first remaining

private def wipeMatrix (matrix : @& Array Block) : BaseIO Unit := do
  for i in [:matrix.size] do
    if h : i < matrix.size then
      Secret.wipe matrix[i].val

/-- Wipe only the first `count` initialized seed blocks (blocks 0 and 1 per lane),
    leaving unpopulated public `zeroBlock` placeholders untouched. -/
private def wipeInitBlocks (matrix : @& Array Block) (laneBlocks count : Nat) : BaseIO Unit := do
  for k in [:count] do
    let idx := (k / 2) * laneBlocks + (k % 2)
    if h : idx < matrix.size then
      Secret.wipe matrix[idx].val

private def initMatrix {n : Nat} (matrix : Array Block) (hMat : matrix.size = n)
    (initial : @& ByteArray) (lanes laneBlocks : Nat) :
    IO { a : Array Block // a.size = n } := do
  let mut matrix : { a : Array Block // a.size = n } := ⟨matrix, hMat⟩
  let mut initialized : Nat := 0
  for lane in [:lanes] do
    for block in [:2] do
      let input := initial.copySlice 0 (buffer 72) 0 64
      let input := put32 (put32 input 64 block.toUInt32) 68 lane.toUInt32
      let seed ←
        try
          try expand input 1024 (buffer 1024) 0
          finally Secret.wipe input
        catch error =>
          wipeInitBlocks matrix.val laneBlocks initialized
          throw error
      let idx := lane * laneBlocks + block
      if hSeed : seed.size = 1024 then
        if hIdx : idx < matrix.val.size then
          let next := matrix.val.set idx ⟨seed, hSeed⟩ hIdx
          matrix := ⟨next, by rw [Array.size_set, matrix.property]⟩
          initialized := initialized + 1
        else
          Secret.wipe seed
          wipeInitBlocks matrix.val laneBlocks initialized
          throw (IO.userError "Argon2id initial block index out of range")
      else
        Secret.wipe seed
        wipeInitBlocks matrix.val laneBlocks initialized
        throw (IO.userError "Argon2id initial block size mismatch")
  return matrix

private def xorLaneTails (matrix : @& Array Block) (laneBlocks : Nat) (offset : USize) :
    Nat → UInt64 → UInt64
  | 0, word => word
  | lanes + 1, word =>
    let idx := lanes * laneBlocks + (laneBlocks - 1)
    let w := if h : idx < matrix.size then wordAt matrix[idx].val offset else 0
    xorLaneTails matrix laneBlocks offset lanes (word ^^^ w)

private def valid (p : Params) (password salt secret associated : @& ByteArray) : Bool :=
  (p.version == 0x13 || p.version == 0x10) && p.passes > 0 &&
    p.lanes > 0 && p.lanes < 2 ^ 24 && p.memoryKiB.toNat ≥ 8 * p.lanes.toNat &&
    p.outputBytes ≥ 4 && salt.size ≥ 8 &&
    p.memoryKiB.toNat * 1024 + 2048 < USize.size &&
    (40 + password.size + salt.size + secret.size + associated.size : Nat) < 2 ^ 32

/-- RFC 9106 Argon2id. Lanes are computed serially, with a barrier at every
    slice. The password belongs to the caller. The output is borrowed only
    for the work in `use`; it and the internal work buffers are then wiped. -/
def withDigest (p : Params) (password salt secret associated : @& ByteArray)
    (use : ByteArray → IO α)
    (phase : String → IO Unit := fun _ => pure ()) (lockInput := false) : IO α := do
  if !valid p password salt secret associated then throw (IO.userError "Argon2id parameters out of range")
  let lanes := p.lanes.toNat
  let segment := p.memoryKiB.toNat / (4 * lanes)
  let laneBlocks := 4 * segment
  let totalBlocks := lanes * laneBlocks
  let nU := totalBlocks.toUSize
  if hNU : nU.toNat = totalBlocks then
    let makeMatrix (input : ByteArray) (wipeInput : BaseIO Unit) :=
      Blake2b.withDigest input 64 (lockTail := lockInput) fun initial => do
        wipeInput
        initMatrix (Array.replicate totalBlocks zeroBlock) Array.size_replicate initial lanes laneBlocks
    let initMat ← if lockInput then
        withLockedInitial p password salt secret associated makeMatrix
      else
        let input := initialInput p password salt secret associated
        try makeMatrix input (Secret.wipe input) finally Secret.wipe input
    let mut matrix := initMat
    let mut addr := zeroBlock
    try phase "initialize"
    catch error =>
      wipeInitBlocks matrix.val laneBlocks (2 * lanes)
      throw error
    for pass in [:p.passes.toNat] do
      for slice in [:4] do
        for lane in [:lanes] do
          let res := fillSegment matrix.val matrix.property addr nU hNU p
            pass.toUSize slice.toUSize lane.toUSize segment.toUSize
          matrix := ⟨res.val.1, res.property⟩
          addr := res.val.2
    try phase "fill"
    catch error =>
      wipeMatrix matrix.val
      Secret.wipe addr.val
      throw error
    let mut result := buffer 1024
    for i in [:128] do
      let offset := 8 * i.toUSize
      let word := xorLaneTails matrix.val laneBlocks offset lanes 0
      result := putWord result offset word
    wipeMatrix matrix.val
    Secret.wipe addr.val
    let length := p.outputBytes.toNat
    try
      let digest ← expand result length (buffer length) 0
      Secret.withBytes digest use
    finally Secret.wipe result
  else
    throw (IO.userError "Argon2id block count out of range")

end Node.Argon2
