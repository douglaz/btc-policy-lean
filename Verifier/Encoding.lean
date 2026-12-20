namespace Verifier.Encoding

def wireRevision : Nat := 5

/-- A fixed-width little-endian field. Callers check policy or wire bounds before encoding. -/
def le (width value : Nat) : ByteArray :=
  ⟨(Array.range width).map fun i => (value >>> (8 * i)).toUInt8⟩

def be (width value : Nat) : ByteArray :=
  ⟨(le width value).data.reverse⟩

def bigValue (bytes : ByteArray) : Nat :=
  bytes.foldl (fun value byte => value * 256 + byte.toNat) 0

def framed (bytes : ByteArray) : ByteArray :=
  le 4 bytes.size ++ bytes

def list (values : List ByteArray) : ByteArray :=
  values.foldl (fun out value => out ++ framed value) (le 4 values.length)

def compactSize (value : Nat) : ByteArray :=
  if value < 253 then ⟨#[value.toUInt8]⟩
  else if value < 2^16 then ⟨#[253]⟩ ++ le 2 value
  else if value < 2^32 then ⟨#[254]⟩ ++ le 4 value
  else ⟨#[255]⟩ ++ le 8 value

end Verifier.Encoding
