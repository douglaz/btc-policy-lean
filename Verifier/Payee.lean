import Verifier.Base58

namespace Verifier

private def bech32Alphabet : Array Char :=
  "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList.toArray

private def bech32Step (state : UInt32) (digit : UInt32) : UInt32 := Id.run do
  let generators : Array UInt32 := #[0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
  let high := state >>> 25
  let mut next := ((state &&& 0x1ffffff) <<< 5) ^^^ digit
  for (generator, i) in generators.zipIdx do
    if (high >>> i.toUInt32) &&& 1 == 1 then next := next ^^^ generator
  return next

private def segwitAddress (hrp : String) (version : UInt32) (program : ByteArray) : String := Id.run do
  let mut data := #[version]
  let mut buffer : UInt32 := 0
  let mut bits := 0
  for byte in program do
    buffer := (buffer <<< 8) ||| byte.toUInt32
    bits := bits + 8
    while bits ≥ 5 do
      bits := bits - 5
      data := data.push ((buffer >>> bits.toUInt32) &&& 31)
  if bits != 0 then
    data := data.push ((buffer <<< (5 - bits).toUInt32) &&& 31)
  let mut checksum : UInt32 := 1
  for c in hrp do checksum := bech32Step checksum (c.toNat.toUInt32 >>> 5)
  checksum := bech32Step checksum 0
  for c in hrp do checksum := bech32Step checksum (c.toNat.toUInt32 &&& 31)
  for digit in data do checksum := bech32Step checksum digit
  for _ in [:6] do checksum := bech32Step checksum 0
  checksum := checksum ^^^ (if version == 0 then 1 else 0x2bc830a3)
  let mut result := hrp ++ "1"
  for digit in data do result := result.push (bech32Alphabet[digit.toNat]?.getD 'q')
  for i in [:6] do
    let digit := (checksum >>> (5 * (5 - i)).toUInt32) &&& 31
    result := result.push (bech32Alphabet[digit.toNat]?.getD 'q')
  return result

private def segwitProgram (script : ByteArray) : Option (UInt32 × ByteArray) := do
  let opcode ← (script[0]? : Option UInt8)
  let width ← (script[1]? : Option UInt8)
  guard (script.size == 2 + width.toNat)
  if opcode == 0 && (width == 20 || width == 32) then
    return (0, script.extract 2 script.size)
  guard (0x51 ≤ opcode && opcode ≤ 0x60 && 2 ≤ width && width ≤ 40)
  return ((opcode - 0x50).toUInt32, script.extract 2 script.size)

private def base58Address (version : UInt8) (payload : ByteArray) : String := Id.run do
  let prefixed := ByteArray.mk #[version] ++ payload
  let bytes := prefixed ++ (doubleSha256 prefixed).extract 0 4
  let alphabet := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.toArray
  let mut value := bytes.data.foldl (fun n byte => n * 256 + byte.toNat) 0
  let mut digits := []
  while value != 0 do
    digits := alphabet[value % 58]?.getD '1' :: digits
    value := value / 58
  let zeros := (bytes.data.toList.takeWhile (· == 0)).length
  return String.ofList (List.replicate zeros '1' ++ digits)

/-- Render the address on the sealed network, or the lowercase script hex when it has no address. -/
def renderPayee (network : String) (script : ByteArray) : String :=
  let mainnet := network == "bitcoin"
  if let some (version, program) := segwitProgram script then
    let hrp := if mainnet then "bc" else if network == "regtest" then "bcrt" else "tb"
    segwitAddress hrp version program
  else if script.size == 25 && script.extract 0 3 == ByteArray.mk #[0x76, 0xa9, 20] &&
      script.extract 23 25 == ByteArray.mk #[0x88, 0xac] then
    base58Address (if mainnet then 0 else 111) (script.extract 3 23)
  else if script.size == 23 && script.extract 0 2 == ByteArray.mk #[0xa9, 20] &&
      (script[22]? : Option UInt8) == some 0x87 then
    base58Address (if mainnet then 5 else 196) (script.extract 2 22)
  else hexEncode script

/-- The witness program of a segwit address, before its checksum, padding and network are known to be right. -/
private def readSegwit (address : String) : Option ByteArray := do
  let digits ← (← (address.splitOn "1").getLast?).toList.mapM fun c => bech32Alphabet.toList.idxOf? c
  let version ← digits.head?
  let body := (digits.drop 1).take (digits.length - 7)
  let width := 5 * body.length / 8
  -- A later version, or another width of version 1, is a script that anyone can spend today.
  guard ((version == 0 && (width == 20 || width == 32)) || (version == 1 && width == 32))
  let value := body.foldl (fun n digit => 32 * n + digit) 0
  let program := Encoding.be width (value >>> (5 * body.length - 8 * width))
  return ByteArray.mk #[if version == 0 then 0 else 0x51, width.toUInt8] ++ program

private def readBase58 (address : String) : Option ByteArray := do
  let payload ← decodeBase58Check address
  guard (payload.size == 21)
  let version ← (payload[0]? : Option UInt8)
  let hash := payload.extract 1 21
  if version == 0 || version == 111 then
    return ByteArray.mk #[0x76, 0xa9, 20] ++ hash ++ ByteArray.mk #[0x88, 0xac]
  guard (version == 5 || version == 196)
  return ByteArray.mk #[0xa9, 20] ++ hash ++ ByteArray.mk #[0x87]

/-- The script of an address on the sealed network. `renderPayee` must give the same address back, which checks
    the checksum, the padding and the network. A segwit address in capitals is the same address. -/
def readPayee (network address : String) : Option ByteArray := do
  -- The longest address has 90 characters.
  guard (address.length ≤ 90)
  let lowered := if address == address.toUpper then address.toLower else address
  if let some script := readSegwit lowered then
    if renderPayee network script == lowered then return script
  let script ← readBase58 address
  guard (renderPayee network script == address)
  return script

end Verifier
