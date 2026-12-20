import Node.S25.Assembly
import Node.Envelope
import Verifier.HMAC

/-!
The escape-operator exchange on the one connection `[escape_operator]` pins: plaintext to a
loopback endpoint, or TLS 1.3 to a routable one whose certificate carries the pinned key. Both
sides hold the credential, which never crosses the socket. Each proves it with an
HMAC-SHA-512 over this vault, recipient, parent txid and a fresh value from each side. The
listener proves first, the node sends the parent with its own proof, and only a receipt
proved over the same values counts as an export.
-/

namespace Node.S25Operator

open S25 Verifier Http BackendJson

/-- The values both proofs cover, as the exact text sent on the socket. -/
structure Transcript where
  wallet : String
  recipient : Nat
  txid : String
  challenge : ByteArray
  answer : ByteArray := .empty

/-- Who proves what. The role is inside the MAC, so no proof can stand in for another. -/
inductive Role where
  | listener | node | receipt

def Role.label : Role → String
  | .listener => "listener"
  | .node => "node"
  | .receipt => "receipt"

private def concat (parts : List ByteArray) : ByteArray :=
  assemble parts 0 (parts.foldl (fun size part => size + part.size) 0)

/-- One value per line. No value can hold a line break, so the text has one reading. -/
def Transcript.message (t : Transcript) (role : Role) : ByteArray :=
  concat [s!"btc-policy-node escape operator v1\n{role.label}\n{t.wallet}\n{t.recipient}\n{t.txid}\n".toUTF8,
    t.challenge, "\n".toUTF8, t.answer]

def Transcript.fields (t : Transcript) : ByteArray :=
  ("{" ++ s!"\"wallet_id\":\"{t.wallet}\",\"recipient\":{t.recipient},\"txid\":\"{t.txid}\",\"challenge\":\"").toUTF8

/-- The key is the 32-byte credential the configuration holds. -/
def Transcript.mac (t : Transcript) (role : Role) (credential : @& ByteArray) : IO ByteArray :=
  Secret.withBytes (t.message role) fun message => do
    let digest ← hmacSha512WithBuffers credential message Secret.withBytes
    Secret.withBytes digest fun bytes => pure (Secret.frameHex .empty bytes .empty)

/-- Reads every byte whatever the first difference is. -/
def sameText (left right : @& ByteArray) : Bool := Id.run do
  if left.size != right.size then return false
  let mut seen : UInt8 := 0
  for i in [:left.size] do
    seen := seen ||| (Secret.byteAt left i ^^^ Secret.byteAt right i)
  return seen == 0

/-- Bounds on one exchange with the escape operator. The first covers the handshake too. -/
def sessionMs : Nat := 2000
def exportMs : Nat := 5000
def replyBytes : Nat := 4096

private def checkSession (ask : Transcript) (credential : ByteArray) (status : Nat)
    (reply : ByteArray) : IO (Option ByteArray) := do
  unless status == 200 do return none
  let .ok #[answerField, proofField] := Wire.fields reply [("answer", .string 64), ("proof", .string 128)]
    | return none
  let answer := answerField.bytes reply
  let t := { ask with answer }
  let fresh := answer.size == 64 && Envelope.lowerHex answer
  let proven ← try
    if !fresh then pure false else
      Secret.withBytes (← t.mac .listener credential) fun expected =>
        Secret.withBytes (proofField.bytes reply) fun proof => pure (sameText proof expected)
  catch _ => pure false
  if proven then return some answer
  Secret.wipe answer
  return none

/-- Posts the exact parent with the node's proof. Only HTTP 200 with the listener's receipt
    counts as an export; another status is a refusal and anything else is unknown. -/
private def exportParent (link : Http.Link) (op : Configuration.EscapeOperator) (t : Transcript)
    (parent : S25Assembly.ExportedParent) (fence : WriteFence) : IO BackendResult := do
  let proof ← t.mac .node op.credential
  let outputs := String.intercalate "," (parent.outputs.map fun (i, a) => s!"[{i},{a}]")
  let body ← Secret.withBytes proof fun proof =>
    Secret.withBytes (concat [t.fields, t.challenge, "\",\"answer\":\"".toUTF8, t.answer,
      "\",\"proof\":\"".toUTF8, proof,
      s!"\",\"vsize\":{parent.size},\"fee\":{parent.fee},\"outputs\":[{outputs}],\"hex\":\"".toUTF8]) fun head =>
      pure (Secret.frameHex head parent.bytes "\"}".toUTF8)
  Secret.withBytes body fun body => do
    Secret.withBytes (← t.mac .receipt op.credential) fun receipt => do
      let reply ← (postOperator link op.endpoint body replyBytes (fun status reply => do
        if status != 200 then return .refused
        let .ok #[given] := Wire.fields reply [("receipt", .string 128)] | return .unknown
        Secret.withBytes (given.bytes reply) fun bytes =>
          return if sameText receipt bytes then .broadcast else .unknown)
        fence exportMs.toUInt64).run
      return reply.toOption.getD .unknown

/-- A verified session owns the connection and both nonces through the core decision. -/
def openOperator (shared : S25State.Shared) (operator : Option Configuration.EscapeOperator) (parent : Digest) :
    IO (Option S25Assembly.Operator) := do
  let some op := operator | return none
  let proof := op.tlsKey.elim Proof.plain Proof.key
  let some link ← connectLink shared.link op.endpoint sessionMs proof | return none
  let some challenge ← Secret.randomBytes 32 | do
    link.close
    return none
  let challenge ← Secret.withBytes challenge fun bytes => pure (Secret.frameHex .empty bytes .empty)
  let wallet := shared.config.policy.wallet
  let ask : Transcript := {
    wallet := hexEncode (Encoding.be 32 wallet), recipient := op.recipient
    txid := display parent, challenge }
  let reply ← try
    Secret.withBytes (concat [ask.fields, challenge, "\"}".toUTF8]) fun body =>
      (postOperator link op.endpoint body replyBytes (checkSession ask op.credential) .allow).run
  catch _ => pure (.error .transport)
  let .ok (some answer) := reply | do
    link.close
    Secret.wipe challenge
    return none
  let close := do
    link.close
    Secret.wipe challenge
    Secret.wipe answer
  return some ⟨⟨wallet, op.recipient, parent, S25Config.operatorLink op, true, true⟩, exportParent link op { ask with answer }, close⟩

end Node.S25Operator
