import Std.Data.TreeSet
import Verifier.Transaction

namespace Verifier.ParentPresence

structure Span where
  start : Nat
  size : Nat

def Span.endPos (span : Span) : Nat := span.start + span.size

structure Entry where
  kind : Nat
  keyData : Span
  value : Span

structure Frame where
  unsigned : Span
  inputs : Array (Array Entry)
  outputs : Array (Array Entry)
  parentPresent : Bool
  globalEnd : Nat

open Binary

private def readSpan (width : Nat) : Parser Span := do
  let start ← position
  skip width
  return ⟨start, width⟩

private def compareKey (bytes : @& ByteArray) (a b : Span) : Ordering := Id.run do
  for i in [:min a.size b.size] do
    let difference := compare bytes[a.start + i]? bytes[b.start + i]?
    if difference != .eq then return difference
  return compare a.size b.size

private def readMap : Parser (Array Entry) := do
  let bytes := (← get).bytes
  let mut entries := #[]
  let mut keys : Std.TreeSet Span (compareKey bytes) := {}
  repeat
    let width ← compactSize
    if width == 0 then break
    let keyStart ← position
    requireCount width 1
    let key := ⟨keyStart, width⟩
    if keys.contains key then fail .duplicateKey
    keys := keys.insert key
    let kind ← compactSize
    let keyDataStart ← position
    unless keyDataStart ≤ key.endPos do fail
    let keyData ← readSpan (key.endPos - keyDataStart)
    let value ← readSpan (← compactSize)
    entries := entries.push ⟨kind, keyData, value⟩
  return entries

private def unsignedCounts : Parser (Nat × Nat) := do
  skip 4
  let nInputs ← compactSize
  requireCount nInputs 41
  for _ in [:nInputs] do
    skip 36
    unless (← compactSize) == 0 do fail
    skip 4
  let nOutputs ← compactSize
  requireCount nOutputs 9
  for _ in [:nOutputs] do
    skip 8
    skip (← compactSize)
  skip 4
  return (nInputs, nOutputs)

private def globalUnsigned : Parser Span := do
  for expected in #[0x70, 0x73, 0x62, 0x74, 0xff] do
    unless (← byte) == expected do fail
  let mut unsigned := none
  for entry in ← readMap do
    if entry.kind == 0 then
      unless entry.keyData.size == 0 do fail
      unsigned := some entry.value
    else if entry.kind == 0xfb then
      unless entry.keyData.size == 0 && entry.value.size == 4 do fail
      let cursor ← get
      let (version, _) ← fun state =>
        (uint 4 |>.run { cursor with pos := entry.value.start }).map (·, state)
      unless version == 0 do fail
  let some raw := unsigned | fail
  return raw

/-- Read only the unsigned span for an ingress backend lookup. -/
def unsignedSpan (bytes : ByteArray) : Except Binary.Error Span :=
  (globalUnsigned.run ⟨bytes, 0⟩).map Prod.fst

/-- Locate the input maps and detect PSBT_IN_NON_WITNESS_UTXO by its key.
    The reader treats each value as a span and never opens a parent transaction. -/
private def frame (maxUnsigned : Option Nat) : Parser Frame := do
  let raw ← globalUnsigned
  let globalEnd ← position
  if maxUnsigned.any (· < raw.size) then fail
  let ((nInputs, nOutputs), txEnd) ← fun state =>
    (unsignedCounts.run { state with pos := raw.start }).map (·, state)
  unless txEnd.pos == raw.endPos do fail
  requireCount (nInputs + nOutputs) 1
  let mut inputs := #[]
  let mut outputs := #[]
  let mut present := false
  for _ in [:nInputs] do
    let entries ← readMap
    for entry in entries do
      if entry.kind == 0 then
        unless entry.keyData.size == 0 do fail
        present := true
    inputs := inputs.push entries
  for _ in [:nOutputs] do
    outputs := outputs.push (← readMap)
  return ⟨raw, inputs, outputs, present, globalEnd⟩

def inspect (bytes : ByteArray) (maxUnsigned : Option Nat := none) : Except Binary.Error Frame :=
  Binary.exact (frame maxUnsigned) bytes

/-- `SPN-8`, after `OPR-46` strips it: a PSBT carrying a `non_witness_utxo` is refused. -/
def admitsParent (present : Bool) : Bool := !present

end Verifier.ParentPresence
