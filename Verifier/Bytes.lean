namespace Verifier

/-- Check the entire input before narrowing any of its values. -/
def checkedBytes (bytes : List Nat) : Option ByteArray :=
  if bytes.all (· < 256) then
    some ⟨(bytes.map UInt8.ofNat).toArray⟩
  else none

theorem checkedBytes_preserves (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) :
    (checkedBytes bytes).map (fun ba => ba.data.toList.map UInt8.toNat) = some bytes := by
  have bounded : bytes.all (· < 256) = true := by simpa using h
  simp only [checkedBytes, bounded, ite_true, Option.map_some, List.map_map]
  congr 1
  calc
    bytes.map (UInt8.toNat ∘ UInt8.ofNat) = bytes.map id := by
      apply List.map_congr_left
      intro b hb
      simp [Nat.mod_eq_of_lt (h b hb)]
    _ = bytes := List.map_id _

private def hexDigit (n : UInt8) : Char :=
  Char.ofNat (n.toNat + if n < 10 then '0'.toNat else 'a'.toNat - 10)

def hexEncode (bytes : ByteArray) : String := Id.run do
  let mut result := ""
  for byte in bytes do
    result := (result.push (hexDigit (byte >>> 4))).push (hexDigit (byte &&& 15))
  return result

private def hexValue (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

def hexDecode (input : String) : Option ByteArray := do
  let mut bytes := ByteArray.empty
  let mut high := none
  for c in input do
    let digit ← hexValue c
    match high with
    | none => high := some digit
    | some nibble =>
      bytes := bytes.push (nibble <<< 4 ||| digit)
      high := none
  if high.isSome then none else some bytes

end Verifier
