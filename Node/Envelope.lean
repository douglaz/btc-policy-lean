import Node.Config
import Node.TaggedHash
import Node.Wire

namespace Node.Envelope

open Verifier
open Verifier.Encoding (le)

inductive Rejection where
  | MALFORMED_JSON | OVERSIZED_BODY | BAD_PROTOCOL_VERSION | WRONG_WALLET | WRONG_MANIFEST
  | WRONG_RECIPIENT | UNKNOWN_SENDER | BAD_CHANNEL_SIG | STALE_TIMESTAMP | REPLAYED_NONCE
  | MALFORMED_PAYLOAD | UNKNOWN_MSG_TYPE | PAYLOAD_WALLET_MISMATCH | SIGNER_MISMATCH
  | WRONG_SIGHASH_TYPE | WRONG_TXID | WRONG_USER_SIG_HASH | WRONG_INPUT | BAD_PARTIAL_SIG
  deriving BEq, Repr

def Rejection.code (reason : Rejection) : String :=
  (reprStr reason).splitOn "." |>.getLastD ""

def Rejection.codes : List String :=
  ([.MALFORMED_JSON, .OVERSIZED_BODY, .BAD_PROTOCOL_VERSION, .WRONG_WALLET, .WRONG_MANIFEST,
    .WRONG_RECIPIENT, .UNKNOWN_SENDER, .BAD_CHANNEL_SIG, .STALE_TIMESTAMP, .REPLAYED_NONCE,
    .MALFORMED_PAYLOAD, .UNKNOWN_MSG_TYPE, .PAYLOAD_WALLET_MISMATCH, .SIGNER_MISMATCH,
    .WRONG_SIGHASH_TYPE, .WRONG_TXID, .WRONG_USER_SIG_HASH, .WRONG_INPUT, .BAD_PARTIAL_SIG]
    : List Rejection).map Rejection.code

structure Header where
  protocol : Nat := 4
  wallet : ByteArray
  manifest : ByteArray
  sender : Nat
  recipient : Nat
  nonce : ByteArray
  timestamp : Nat

private def schema (bound : Nat) (revision : Nat) : List (String × Wire.FieldKind) :=
  [("msg_type", .string bound), ("protocol_version", .uint (2^32)),
   ("wallet_id", .string 64), ("manifest_hash", .string 64),
   ("sender_node_id", .uint (2^16)), ("recipient_node_id", .uint (2^16)),
   ("payload_b64", .string bound), ("nonce", .string 32),
   ("timestamp", .uint (if revision == 5 then 2^64 else 2^53)),
   ("channel_sig", .string bound)]

def lowerHex (bytes : @& ByteArray) : Bool :=
  bytes.size % 2 == 0 && !Secret.anyByte bytes (fun b => !((48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)))

/-- Decode already validated lowercase hex into a fresh byte array. -/
def decodeHex (hex : @& ByteArray) : ByteArray := Id.run do
  let nibble := fun b : UInt8 => if b ≤ 57 then b - 48 else b - 87
  let mut result := Secret.buffer (hex.size / 2)
  for i in [:result.size] do
    let high := nibble (Secret.byteAt hex (2*i))
    let low := nibble (Secret.byteAt hex (2*i+1))
    result := Secret.put result i ((high <<< 4) ||| low)
  return result

private def withHex (raw : @& ByteArray) (field : Wire.Field) (size : Nat)
    (use : ByteArray → IO (Except Rejection α)) : IO (Except Rejection α) :=
  Secret.withBytes (field.bytes raw) fun bytes => do
    unless bytes.size == 2 * size && lowerHex bytes do return .error .MALFORMED_JSON
    Secret.withBytes (decodeHex bytes) use

private def digestInput (h : Header) (kind payload : @& ByteArray) : ByteArray := Id.run do
  let fields := [le 4 kind.size, kind, le 4 h.protocol, h.wallet, h.manifest,
    le 2 h.sender, le 2 h.recipient, le 4 payload.size, payload,
    le 4 h.nonce.size, h.nonce, le 8 h.timestamp]
  let mut out := Secret.buffer (fields.foldl (fun size field => size + field.size) 0)
  let mut offset := 0
  for field in fields do
    out := field.copySlice 0 out offset field.size
    offset := offset + field.size
  return out

/-- The payload and all hash working storage stay in scoped, final-size arrays. -/
def withDigest (h : Header) (kind payload : @& ByteArray) (use : ByteArray → IO α) : IO α :=
  Secret.withBytes (digestInput h kind payload) fun message =>
    TaggedHash.withTaggedHash "btc-policy/channel-envelope/v0" message use

structure Identity where
  id : Nat
  wallet : ByteArray
  manifest : ByteArray
  members : List Configuration.Member
  /-- The manifest pins routable endpoints, so every channel link runs TLS 1.3. -/
  routable : Bool := false

def Identity.ofConfig (cfg : Configuration.Loaded) (prepared : Configuration.Prepared) : Identity :=
  ⟨prepared.channel.id, cfg.vault.walletId,
    (hexDecode prepared.channel.expectedManifestHash).getD .empty, prepared.members, prepared.routable⟩

/-- What a peer's endpoint proves before a byte is written to it: over TLS, a certificate
    bound to the channel key sealed at the peer's manifest position. Node ids are positions. -/
def Identity.proof (identity : Identity) (peer : Nat) : Http.Proof :=
  if identity.routable then .member peer else .plain

/-- Structural and identity checks precede authentication. The consumer borrows the authenticated
    bytes for the duration of its call. Before authentication any field can hold request bytes.
    `bound` is the member the connection's certificate is bound to: an envelope that names
    another sender is refused before its signature is read. -/
def receive (identity : Identity) (raw : ByteArray)
    (use : Header → ByteArray → ByteArray → IO α) (revision := 4) (bound : Option Nat := none) :
    IO (Except Rejection α) := do
  let padding := if revision == 5 then some (Framing.outerOverhead, some 6) else none
  let .ok #[kind, .uint protocol, wallet, manifest, .uint senderId, .uint recipient,
         payload, nonce, .uint timestamp, signature] := Wire.fields raw (schema raw.size revision) padding
    | return .error .MALFORMED_JSON
  withHex raw wallet 32 fun wallet =>
  withHex raw manifest 32 fun manifest =>
  withHex raw nonce 16 fun nonce =>
    Secret.withBytes (signature.bytes raw) fun signature => do
      unless lowerHex signature do return .error .MALFORMED_JSON
      let h : Header := ⟨protocol, wallet, manifest, senderId, recipient, nonce, timestamp⟩
      if h.protocol != revision then return .error .BAD_PROTOCOL_VERSION
      if !Secret.equalBytes h.wallet identity.wallet then return .error .WRONG_WALLET
      if !Secret.equalBytes h.manifest identity.manifest then return .error .WRONG_MANIFEST
      if h.recipient != identity.id then return .error .WRONG_RECIPIENT
      let some sender := identity.members.find? (·.peer.id == h.sender) | return .error .UNKNOWN_SENDER
      if h.sender == identity.id || bound.any (· != h.sender) then return .error .UNKNOWN_SENDER
      if signature.size > 144 then return .error .BAD_CHANNEL_SIG
      Secret.withBytes (decodeHex signature) fun der =>
        Secret.withBytes (kind.bytes raw) fun kind =>
          Secret.withBytes (payload.bytes raw) fun payload => do
            let verdict ← withDigest h kind payload fun digest =>
              Secret.verifySignature sender.channelKey der digest
            if verdict != .valid then return .error .BAD_CHANNEL_SIG
            .ok <$> use h kind payload

private def jsonPrefix (h : Header) (kind : String) : ByteArray :=
  ("{" ++ s!"\"msg_type\":\"{kind}\",\"protocol_version\":{h.protocol},\"wallet_id\":\"{hexEncode h.wallet}\"," ++
   s!"\"manifest_hash\":\"{hexEncode h.manifest}\",\"sender_node_id\":{h.sender},\"recipient_node_id\":{h.recipient}," ++
   "\"payload_b64\":\"").toUTF8

private def jsonTail (h : Header) : ByteArray :=
  (s!"\",\"nonce\":\"{hexEncode h.nonce}\",\"timestamp\":{h.timestamp},\"channel_sig\":\"").toUTF8

def relayBound (size : Nat) : Nat :=
  let worst : Header :=
    ⟨4, Secret.buffer 32, Secret.buffer 32, 65535, 65535, Secret.buffer 16, 2^53 - 1⟩
  (jsonPrefix worst "request").size + 4 * ((size + 2) / 3) + (jsonTail worst).size + 146

private def serialize (h : Header) (kind : String) (payload der : @& ByteArray) : Option ByteArray := do
  let head := jsonPrefix h kind
  let tail := jsonTail h
  let atSig := head.size + payload.size + tail.size
  let size := if h.protocol == 5 then Framing.outerOverhead + payload.size else atSig + 146
  let ending := atSig + 2*der.size
  guard (ending + 2 ≤ size)
  return Id.run do
    let mut out := Secret.buffer size
    out := head.copySlice 0 out 0 head.size
    out := payload.copySlice 0 out head.size payload.size
    out := tail.copySlice 0 out (head.size + payload.size) tail.size
    let alphabet := "0123456789abcdef".toUTF8
    for i in [:der.size] do
      let byte := Secret.byteAt der i
      out := Secret.put out (atSig + 2*i) (Secret.byteAt alphabet (byte >>> 4).toNat)
      out := Secret.put out (atSig + 2*i + 1) (Secret.byteAt alphabet (byte &&& 15).toNat)
    out := Secret.put out ending 34
    out := Secret.put out (ending + 1) 125
    for i in [ending + 2:size] do out := Secret.put out i 32
    return out

/-- The caller owns the padded envelope. No separate hex signature string is allocated. -/
def sign (key : Secret.Key) (h : Header) (kind : String) (payload : @& ByteArray) : IO (Option ByteArray) :=
  withDigest h kind.toUTF8 payload fun digest => do
    let some der ← Secret.signDigest key digest | return none
    Secret.withBytes der fun der =>
      return if der.size ≤ 72 then serialize h kind payload der else none

def encodeBase64 (input : @& ByteArray) : ByteArray := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut out := Secret.buffer (4 * ((input.size + 2) / 3))
  for i in [0:input.size:3] do
    let start := 4 * (i / 3)
    let a := Secret.byteAt input i
    let b := Secret.byteAt input (i + 1)
    let c := Secret.byteAt input (i + 2)
    out := Secret.put out start (Secret.byteAt alphabet (a >>> 2).toNat)
    out := Secret.put out (start + 1) (Secret.byteAt alphabet (((a &&& 3) <<< 4) ||| (b >>> 4)).toNat)
    out := Secret.put out (start + 2) (if i + 1 ≥ input.size then 61 else
      Secret.byteAt alphabet (((b &&& 15) <<< 2) ||| (c >>> 6)).toNat)
    out := Secret.put out (start + 3) (if i + 2 ≥ input.size then 61 else Secret.byteAt alphabet (c &&& 63).toNat)
  return out

end Node.Envelope
