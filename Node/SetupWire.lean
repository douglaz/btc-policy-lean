import Node.Config
import Node.Framing

namespace Node.SetupWire

open Verifier

def checkDigest (configuration : ByteArray) : ByteArray :=
  taggedHash "btc-policy/setup-check/v0" configuration

def attemptHash (attempt : ByteArray) : String :=
  hexEncode (taggedHash "btc-policy/setup-attempt/v0" attempt)

def checkCode (digest : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toUTF8
  let mut encoded := ""
  for group in [:16] do
    if group != 0 && group % 4 == 0 then encoded := encoded.push '-'
    let bit := group * 5
    let offset := bit / 8
    let word := (Secret.byteAt digest offset).toNat * 256 + (Secret.byteAt digest (offset + 1)).toNat
    encoded := encoded.push (Char.ofNat (Secret.byteAt alphabet ((word >>> (11 - bit % 8)) % 32)).toNat)
  return encoded

def bindingDigest (guardian peer : ByteArray) : ByteArray :=
  taggedHash "btc-policy/tls-setup-binding/v0" (guardian ++ peer)

def binds (guardian presented auth : ByteArray) : Bool :=
  presented.size == 96 && Secret.verifyCompact auth
    (bindingDigest guardian (presented.extract 0 32)) (presented.extract 32 96)

def tlsProfile (seed : ByteArray) : BaseIO (Option Http.Tls) :=
  Http.Tls.unbound seed (Secret.buffer 32) (Secret.buffer 33) .empty

def endpointsForm (endpoints : List String) : Option SocketAddress.Form := do
  let form ← endpoints.head?.bind SocketAddress.form
  guard (endpoints.eraseDups == endpoints && endpoints.all (fun endpoint => SocketAddress.form endpoint == some form))
  return form

structure Code where
  endpoints : List String
  tlsKey : ByteArray
  secret : Secret.Locked

private def slash : ByteArray := "/".toUTF8

def makeCode (endpoints : List String) (tlsKey : ByteArray) (secret : Secret.Locked)
    (use : ByteArray → IO α) : IO α :=
  secret.withBytes fun raw =>
    Secret.withBytes (Secret.hexBytes raw) fun hex =>
      Secret.withBytes (Secret.joined [s!"btcpolicy1/{",".intercalate endpoints}/{hexEncode tlsKey}/".toUTF8, hex])
        fun text => TaggedHash.withSha256 text fun digest =>
          Secret.withBytes (Secret.joined [text, slash, (hexEncode (digest.extract 0 4)).toUTF8]) use

/-- WIR-45 checks the checksum before decoding any component. The secret is never a String. -/
def readCode (raw : ByteArray) : IO (Option Code) := do
  let space := fun (byte : UInt8) => byte == 32 || (9 ≤ byte && byte ≤ 13)
  let mut start := 0
  let mut stop := raw.size
  while start < stop && space (Secret.byteAt raw start) do start := start + 1
  while start < stop && space (Secret.byteAt raw (stop - 1)) do stop := stop - 1
  let mut separators := []
  for at_ in [start:stop] do
    if Secret.byteAt raw at_ == 47 then separators := at_ :: separators
  let [checksum, secret, key, endpoints] := separators | return none
  unless stop == checksum + 9 do return none
  let valid ← Secret.withBytes (raw.extract start checksum) fun counted =>
    TaggedHash.withSha256 counted fun digest =>
      Secret.withBytes (raw.extract (checksum + 1) stop) fun offered =>
        pure (Secret.equalBytes offered (Secret.hexBytes (digest.extract 0 4)))
  unless valid && raw.extract start endpoints == "btcpolicy1".toUTF8 do return none
  let some text := String.fromUTF8? (raw.extract (endpoints + 1) key) | return none
  let addresses := text.splitOn ","
  unless (endpointsForm addresses).isSome do return none
  let some tlsKey := Secret.decodeHex (raw.extract (key + 1) secret) 32 | return none
  Secret.withBytes (raw.extract (secret + 1) checksum) fun hex => do
    let some bytes := Secret.decodeHex hex 16 | return none
    let held ← Secret.withBytes bytes (fun bytes => liftM (Secret.lockBytes bytes))
    return held.map fun secret => ⟨addresses, tlsKey, secret⟩

inductive Route where
  | pair | endorse | prepare | start
  deriving BEq

def Route.ofPath : String → Option Route
  | "/setup/pair" => some .pair
  | "/setup/endorse" => some .endorse
  | "/setup/prepare" => some .prepare
  | "/setup/start" => some .start
  | _ => none

def Route.path : Route → String
  | .pair => "/setup/pair"
  | .endorse => "/setup/endorse"
  | .prepare => "/setup/prepare"
  | .start => "/setup/start"

def Route.bound : Route → Nat
  | .pair | .start => 4096
  | .prepare => 16384
  | .endorse => 1048576

inductive Request where
  | pair (version : Nat) (coordinator : String) (secret : Wire.Field)
  | endorse (configuration : Wire.Field)
  | prepare (check : ByteArray) (attempt : ByteArray) (endorsements : List String)
      (normal duress : Wire.Field) (credential : Option Wire.Field)
  | start (attempt : ByteArray)

private def hexField (body : ByteArray) (field : Wire.Field) (size : Nat) : Option ByteArray :=
  Secret.decodeHex (field.bytes body) size

private def secretHexValid (body : ByteArray) (field : Wire.Field) (size : Nat) : IO Bool :=
  Secret.withBytes (field.bytes body) fun hex => do
    let some raw := Secret.decodeHex hex size | return false
    Secret.wipe raw
    return true

def decode (route : Route) (body : ByteArray) : IO (Option Request) := do
  let parse := Wire.fields body
  match route with
  | .pair =>
    let .ok #[.uint version, secret, key] := parse [("protocol_version", .uint (StrictJson.maxInteger + 1)),
      ("secret", .string 32), ("coordinator_auth_pubkey", .string 66)] | return none
    unless ← secretHexValid body secret 16 do return none
    unless (hexField body key 33).isSome do return none
    return (String.fromUTF8? (key.bytes body)).map fun key => .pair version key secret
  | .endorse =>
    let .ok #[text] := parse [("configuration", .string route.bound)] | return none
    return some (.endorse text)
  | .prepare =>
    let schema := [("check", .string 64), ("attempt", .string 64), ("endorsements", .strings),
      ("normal_pin", .string route.bound), ("duress_pin", .string route.bound)]
    let parsed := match parse (schema ++ [("read_credential", .string 64)]) with
      | .ok fields => fields[5]?.map fun credential => (fields.extract 0 5, some credential)
      | .error _ => (parse schema).toOption.map fun fields => (fields, none)
    let some (fields, credential) := parsed | return none
    if let some field := credential then
      unless ← secretHexValid body field 32 do return none
    let #[check, attempt, signatures, normal, duress] := fields | return none
    return do
      let check ← hexField body check 32
      let attempt ← hexField body attempt 32
      let endorsements ← signatures.texts body
      return .prepare check attempt endorsements normal duress credential
  | .start =>
    let .ok #[attempt] := parse [("attempt", .string 64)] | return none
    return (hexField body attempt 32).map Request.start

def pinValid (bytes : ByteArray) : Bool :=
  1 ≤ bytes.size && bytes.size ≤ 63 && bytes.validateUTF8

end Node.SetupWire
