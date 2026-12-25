import Verifier.Bytes
import Verifier.SHA256

namespace Verifier

namespace Binary

inductive Error where
  | framing
  | duplicateKey
  | mapCounts
  deriving Repr

structure Cursor where
  bytes : ByteArray
  pos : Nat := 0

abbrev Parser := StateT Cursor (Except Error)

def fail (reason : Error := .framing) : Parser α := fun _ => .error reason

def position : Parser Nat := return (← get).pos

def remaining : Parser Nat := do
  let cursor ← get
  return cursor.bytes.size - cursor.pos

def requireCount (count minimumWidth : Nat) : Parser Unit := do
  unless count * minimumWidth ≤ (← remaining) do fail

def byte : Parser UInt8 := do
  let cursor ← get
  let some value := cursor.bytes[cursor.pos]? | fail
  set { cursor with pos := cursor.pos + 1 }
  return value

def skip (size : Nat) : Parser Unit := do
  requireCount size 1
  modify fun cursor => { cursor with pos := cursor.pos + size }

def take (size : Nat) : Parser ByteArray := do
  let cursor ← get
  skip size
  return cursor.bytes.extract cursor.pos (cursor.pos + size)

def uint (width : Nat) : Parser Nat := do
  requireCount width 1
  let mut value := 0
  for shift in [:width] do
    value := value + ((← byte).toNat <<< (shift * 8))
  return value

def compactSize : Parser Nat := do
  match ← byte with
  | 253 =>
    let n ← uint 2
    if n < 253 then fail else pure n
  | 254 =>
    let n ← uint 4
    if n < 65536 then fail else pure n
  | 255 =>
    let n ← uint 8
    if n < 4294967296 then fail else pure n
  | n => pure n.toNat

def varBytes : Parser ByteArray := do take (← compactSize)

def exact (parse : Parser α) (bytes : ByteArray) : Except Error α :=
  (do
    let value ← parse
    unless (← remaining) == 0 do fail
    return value : Parser α).run' { bytes }

end Binary

structure TxInput where
  txid : ByteArray
  vout : Nat
  scriptSig : ByteArray
  sequence : Nat
  deriving BEq

structure TxOutput where
  amount : Nat
  script : ByteArray
  deriving BEq

structure Transaction where
  version : Nat
  inputs : Array TxInput
  outputs : Array TxOutput
  lockTime : Nat
  hasWitness : Bool
  deriving BEq

namespace Transaction

open Binary

private def input : Parser TxInput := do
  return ⟨← take 32, ← uint 4, ← varBytes, ← uint 4⟩

def output : Parser TxOutput := do
  return ⟨← uint 8, ← varBytes⟩

private def parseBody (witness : Bool) : Parser (Transaction × Nat) := do
  let version ← uint 4
  if witness then
    unless (← byte) == 0 && (← byte) == 1 do fail
  let inputCount ← compactSize
  if witness && inputCount == 0 then fail
  requireCount inputCount 41
  let mut inputs := #[]
  for _ in [:inputCount] do
    inputs := inputs.push (← input)
  let outputCount ← compactSize
  requireCount outputCount 9
  let mut outputs := #[]
  for _ in [:outputCount] do
    outputs := outputs.push (← output)
  let endOfOutputs ← position
  if witness then
    requireCount inputCount 1
    let mut anyWitness := false
    for _ in [:inputCount] do
      let stackSize ← compactSize
      requireCount stackSize 1
      anyWitness := anyWitness || stackSize != 0
      for _ in [:stackSize] do
        skip (← compactSize)
    unless anyWitness do fail
  let lockTime ← uint 4
  return (⟨version, inputs, outputs, lockTime, witness⟩, endOfOutputs)

/-- Unsigned transactions require legacy framing. Policy rejects an empty input set. -/
def parseUnsigned (bytes : ByteArray) : Except Binary.Error Transaction :=
  (exact (parseBody false) bytes).map Prod.fst

def parseWitnessFraming (bytes : ByteArray) : Except Binary.Error Transaction :=
  (exact (parseBody true) bytes).map Prod.fst

private def parentFraming (bytes : ByteArray) : Except Binary.Error (Transaction × ByteArray × Nat) := do
  let witness := if h : 4 < bytes.size then bytes[4] == 0 else false
  let (tx, endOfOutputs) ← exact (parseBody witness) bytes
  if tx.inputs.isEmpty then throw .framing
  let stripped := if witness then
    bytes.extract 0 4 ++ bytes.extract 6 endOfOutputs ++ bytes.extract (bytes.size - 4) bytes.size
    else bytes
  return (tx, stripped, endOfOutputs)

/-- The next transaction of a serialized block, with the digest of its stripped form. -/
def next : Parser (Transaction × ByteArray) := do
  let { bytes, pos := start } ← get
  let witness := bytes[start + 4]? == some 0
  let (tx, endOfOutputs) ← parseBody witness
  let stop ← position
  if !witness then return (tx, doubleSha256 (bytes.extract start stop))
  return (tx, doubleSha256 (bytes.extract start (start + 4) ++ bytes.extract (start + 6) endOfOutputs ++
    bytes.extract (stop - 4) stop))

/-- Preserve the input stacks and exact stripped size for block inspection. -/
def parseWithWitness (bytes : ByteArray) (keepStacks := true) :
    Except Binary.Error (Transaction × ByteArray × Nat × Array (List ByteArray)) := do
  let (tx, stripped, start) ← parentFraming bytes
  let id := doubleSha256 stripped
  if !keepStacks then return (tx, id, stripped.size, #[])
  if !tx.hasWitness then return (tx, id, bytes.size, Array.replicate tx.inputs.size [])
  let stacks ← exact (do
    let mut stacks := #[]
    for _ in tx.inputs do
      let mut items := []
      for _ in [:(← compactSize)] do
        items := (← varBytes) :: items
      stacks := stacks.push items.reverse
    return stacks) (bytes.extract start (bytes.size - 4))
  return (tx, id, stripped.size, stacks)

end Transaction

end Verifier
