import Node.Http
import Verifier.StrictJson

namespace Node.BackendJson

open Http
abbrev J := Verifier.StrictJson.Value
abbrev Read := Except Failure

/-- Share only JSON syntax and duplicate-key rejection. Preserve the decimal lexeme. -/
def parse (bytes : ByteArray) : Read J := do
  let some text := String.fromUTF8? bytes | throw .malformed
  (Verifier.StrictJson.parseRequest text).mapError fun _ => .malformed

def field? (v : J) (key : String) : Option J := do
  let .object fields := v | none
  (fields.find? (·.1 == key)).map Prod.snd

def need (v : Option α) : Read α := match v with
  | some x => pure x
  | none => throw .malformed

def field (v : J) (key : String) : Read J :=
  need (field? v key)

def str : J → Read String
  | .string s => pure s
  | _ => throw .malformed

def bool : J → Read Bool
  | .bool b => pure b
  | _ => throw .malformed

def array : J → Read (List J)
  | .array xs => pure xs.toList
  | _ => throw .malformed

def int : J → Read Int
  | .number s => do
    unless s.utf8ByteSize ≤ 20 && s != "-0" do throw .malformed
    need s.toInt?
  | _ => throw .malformed

def nat (v : J) : Read Nat := do
  let .ofNat n ← int v | throw .malformed
  return n

def amount (v : J) : Read Nat := do
  let .number raw := v | throw .malformed
  unless raw.utf8ByteSize ≤ 17 do throw .malformed
  let [whole, fraction] := raw.splitOn "." | throw .malformed
  unless fraction.length == 8 do throw .malformed
  let some sats := (whole ++ fraction).toNat? | throw .malformed
  unless sats ≤ 2100000000000000 do throw .malformed
  return sats

def hex (v : J) : Read ByteArray := do
  need (Verifier.hexDecode (← str v))

def hash (v : J) : Read Nat := do
  let bytes ← hex v
  unless bytes.size == 32 do throw .malformed
  return bytes.data.foldl (fun n b => 256*n + b.toNat) 0

def le (width n : Nat) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity width
  for i in [:width] do bytes := bytes.push (n >>> (8*i)).toUInt8
  return bytes

def display (id : Nat) := Verifier.hexEncode ⟨(le 32 id).data.reverse⟩
def fromLE (b : ByteArray) := b.data.foldr (fun x n => n*256 + x.toNat) 0

end Node.BackendJson
