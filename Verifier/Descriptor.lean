namespace Verifier

private def inputAlphabet : List Char :=
  "0123456789()[],'/*abcdefgh@:$%{}IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ ".toList

private def checksumAlphabet : Array Char := "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList.toArray

private def generators : Array UInt64 :=
  #[0xf5dee51989, 0xa9fdca3312, 0x1bab10e32d, 0x3706b1677a, 0x644d626ffd]

private def descriptorStep (state symbol : UInt64) : UInt64 := Id.run do
  let mut high := state >>> 35
  let mut next := ((state &&& 0x7ffffffff) <<< 5) ^^^ symbol
  for generator in generators do
    if high &&& 1 != 0 then
      next := next ^^^ generator
    high := high >>> 1
  return next

/-- Compute the eight BIP380 checksum characters for a descriptor body. -/
def descriptorChecksum (body : String) : Option String := do
  let mut state := 1
  let mut characterClass := 0
  let mut groupSize := 0
  for c in body do
    let index ← inputAlphabet.idxOf? c
    state := descriptorStep state (index % 32).toUInt64
    characterClass := characterClass * 3 + (index / 32).toUInt64
    groupSize := groupSize + 1
    if groupSize == 3 then
      state := descriptorStep state characterClass
      characterClass := 0
      groupSize := 0
  if groupSize != 0 then
    state := descriptorStep state characterClass
  for _ in [:8] do
    state := descriptorStep state 0
  state := state ^^^ 1
  let mut checksum := ""
  for i in [:8] do
    let index := (state >>> ((7 - i) * 5).toUInt64) &&& 31
    let digit ← checksumAlphabet[index.toNat]?
    checksum := checksum.push digit
  return checksum

/-- Verify the checksum suffix of a descriptor string without parsing its grammar. -/
def verifyDescriptorChecksum (descriptor : String) : Bool :=
  let body := (descriptor.dropEnd 9).toString
  let suffix := (descriptor.takeEnd 9).toString
  (descriptorChecksum body).any (fun checksum => suffix == "#" ++ checksum)

end Verifier
