import Node.PartialStore
import Node.S25State
import Node.S25.Reply
import Node.Sender

namespace Node.S25Partial

open S25
open Verifier.Encoding (be bigValue)

def admittedStep (cfg : S25.Config) (header : ChannelHeader) (msg : PartialMessage)
    (state : NodeState) (env : StepEnv) : StepResult :=
  S25.Node.stepAdmittedPartial cfg state env header msg

/-- Runs a channel step on the connection its message arrived on. -/
def onLink (link : Link) (step : NodeState → StepEnv → StepResult) (state : NodeState) (env : StepEnv) :
    StepResult :=
  step state { env with link }

def wireMessage (msg : PartialStore.Message) : PartialMessage :=
  ⟨bigValue msg.wallet, msg.commitment, msg.txid, bigValue msg.userHash, msg.sighash == 1,
    msg.input, msg.signer, (List.range msg.der.size).map (Secret.byteAt msg.der) ++ [1]⟩

def receivePartial (owner : S25State.Owner) (cfg : S25.Config) (link : Link) (header : ChannelHeader)
    (payload : ByteArray) : IO Routes.Reply := do
  let width := Framing.outerLength Framing.partialLength - Framing.outerOverhead
  -- The 562-byte body ends in two Base64 padding characters.
  unless payload.size == width && Secret.byteAt payload (width - 2) == 61 do
    return Channel.rejected .MALFORMED_PAYLOAD
  unless Wire.canonicalBase64 payload do return Channel.rejected .MALFORMED_PAYLOAD
  let some decoded := Node.Request.decodeBase64 payload | return Channel.rejected .MALFORMED_PAYLOAD
  Secret.withBytes decoded fun decoded => do
    let reply ← PartialStore.withMessage decoded (revision := 5) fun msg => do
      let result ← owner.transact (onLink link (admittedStep cfg header (wireMessage msg)))
      return S25Reply.encode cfg.policy .channel result.obs
    return reply.getD (Channel.rejected .MALFORMED_PAYLOAD)

private def withEnvelope (key : Secret.Key) (header : Envelope.Header) (row : PartialRow)
    (send : ByteArray → IO Delivery) : IO Delivery :=
  let (_, der) := row.share.signature.foldl (fun (i, bytes) byte =>
      (i + 1, Secret.put bytes i byte)) (0, Secret.buffer row.share.signature.length)
  Secret.withBytes der fun signature => do
    let msg : PartialStore.Message := ⟨row.member.commitId, be 32 row.member.wallet, row.member.txid,
      row.share.inputIdx, row.sender, 1, be 32 row.member.userSigHash, signature⟩
    let encoded := PartialStore.serialize msg (row.member.txClass == .escape) 5 (signature.size - 1)
    unless encoded.size == Framing.partialLength do return .dropped
    Secret.withBytes encoded fun inner =>
      Secret.withBytes (Envelope.encodeBase64 inner) fun payload => do
        let some envelope ← Envelope.sign key header "partial" payload | return .retry
        Secret.withBytes envelope send

/-- The partial transport. Its write goes through a link of the node's poison guard. -/
def post (shared : S25State.Shared) (endpoint : String) (body : ByteArray) (limit seconds : Nat)
    (fence : Http.WriteFence) (proof : Http.Proof := .plain) : Http.Call Sender.Reply :=
  Http.postChannel endpoint body limit (min (seconds * 1000) (2^64 - 1))
    (fun status payload => pure (Sender.Reply.classify status payload)) fence (link := some shared.link) proof

/-- The caller supplies the fence for this exact queue entry. `heard` hears how the send
    ended: the peer's reply, or `transport` when none came. -/
private def sendEntry (shared : S25State.Shared) (identity : Envelope.Identity) (key : Secret.Key)
    (endpoint : String) (peer : NodeId) (limit seconds : Nat) (entry : QueueEntry)
    (fence : Http.WriteFence) (heard : Sender.Reply → BaseIO Unit) : IO Delivery := do
  if entry.recipient != peer || identity.id != entry.row.sender ||
      !(identity.members.any fun member => member.peer.id == peer && member.peer.endpoints.contains endpoint) then
    return .retry
  let some nonce ← Secret.randomBytes 16 | return .retry
  let now ← shared.clock.unix
  let header : Envelope.Header := ⟨5, identity.wallet, identity.manifest, identity.id, peer, nonce, now⟩
  withEnvelope key header entry.row fun body => do
    let result ← (post shared endpoint body limit seconds fence (identity.proof peer)).run
    match result with
    | .error .cancelled => pure ()
    | .ok reply => heard reply
    | .error _ => heard .transport
    match result with
    | .ok .accepted => return .sent
    | .ok (.rejected _) => return .dropped
    | _ => return .retry

/-- One endpoint attempt, bounded by `seconds`. Retryable outcomes keep the original queue entry. -/
def dispatchPartial (shared : S25State.Shared) (worker : Locks.Section) (id : Nat)
    (identity : Envelope.Identity) (key : Secret.Key) (endpoint : String)
    (peer : NodeId) (limit seconds : Nat) (beforeFence beforeWrite : BaseIO Unit := pure ())
    (heard : Sender.Reply → BaseIO Unit := fun _ => pure ()) : IO (Option Delivery) :=
  shared.dispatchPartial worker id fun entry fence =>
    sendEntry shared identity key endpoint peer limit seconds entry (heard := heard) fun write => do
      beforeFence
      fence do
        beforeWrite
        write

end Node.S25Partial
