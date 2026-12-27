import Operator.Client
import Std.Time
import Node.TaggedHash
import Verifier.CoreTransaction

/-! The coordinator's requests: plan a transaction, hand it to a signer, submit it. The user
    key signs outside the kit, except under the built-in signer for test networks. -/

namespace Operator.Coordinator

open Verifier
open Psbt (Coin Packet)

def escapeSequence : Nat := 0xfffffffd

private def total (coins : List Coin) : Nat := coins.foldl (· + ·.amount) 0

private def packet (vault : Sealed) (coins : List Coin) (outputs : List (ByteArray × Nat)) : Run Packet := do
  -- `CHN-19`: each output against its own script's dust threshold, equality passing.
  for (script, amount) in outputs do
    unless S25.aboveDust S25.dustRelayFee ⟨script.data.toList, amount⟩ do
      throw s!"an output of {amount} sat is below the {S25.dustThreshold script.data.toList} sat dust threshold of its script"
  need (Packet.build (Psbt.spending coins escapeSequence outputs) coins vault.witness)
    "the planned transaction does not encode"

private def write (directory name : String) (packet : Packet) : Run String := do
  writeText s!"{directory}/{name}" (packet.text ++ "\n")
  return s!"{name} {packet.txid}"

/-- A request as `btc-policy-verify validate` reads it, so that the plan can be read on the
    offline verifier's display before anyone signs, and a signed pair can be sent again. -/
def requestFile (vault : Sealed) (arm : String) (members : List (String × String)) : String :=
  Json.object [(arm, Json.object ([("wallet_id", Json.quote (hexEncode vault.vault.walletId))] ++
    members.map fun (name, value) => (name, Json.quote value)) "  ")] ++ "\n"

private def review : String :=
  "request.json: btc-policy-verify validate SEALED request.json displays it; read that before signing"

/-- Every guardian and the offline validator refuse a fee above a tenth of the coins spent. -/
private def feeCap (fee funds : Nat) : Run Unit := do
  unless fee * 100 ≤ 10 * funds do
    throw s!"a fee of {fee} sat is above 10% of the {funds} sat the chosen coins hold"

/-- A Hot spend with vault change and its Escape over the same coins. The Hot charge a
    guardian reserves is the destination output plus the fee. -/
def planSpend (vault : Sealed) (coins : List Coin) (amount fee escapeFee hotIndex escapeIndex : Nat)
    (out : String) : Run String := do
  let hot ← need vault.vault.allowlist[0]? "the sealed set has no Hot destination"
  let funds := total coins
  let charge := amount + fee
  unless charge ≤ vault.vault.hotMaxPerTx do
    throw s!"Hot charge {charge} sat (output {amount} + fee {fee}) is above hot_max_per_tx {vault.vault.hotMaxPerTx}"
  unless charge ≤ funds do throw s!"the chosen coins hold {funds} sat, below the {charge} sat this spend needs"
  feeCap fee funds
  feeCap escapeFee funds
  let change := funds - charge
  let spend ← packet vault coins
    ([(← scriptAt hot hotIndex, amount)] ++ (if change == 0 then [] else [(vault.script, change)]))
  unless escapeFee < funds do throw "the Escape fee takes the whole value"
  unless (funds - escapeFee) * 100 ≥ funds * vault.vault.escapeCoveragePct do
    throw s!"the Escape would deliver under {vault.vault.escapeCoveragePct}% of the coins"
  let escape ← packet vault coins [(← scriptAt vault.vault.escapeDescriptor escapeIndex, funds - escapeFee)]
  attempt (IO.FS.createDirAll out) s!"cannot create {out}"
  let rows ← [("hot.psbt", spend), ("escape.psbt", escape)].mapM fun (name, packet) => write out name packet
  writeText s!"{out}/request.json" (requestFile vault "spend" [("spend", spend.text), ("escape", escape.text)])
  return "\n".intercalate (rows ++ [review, s!"hot_charge {charge} of hot_max_per_tx {vault.vault.hotMaxPerTx}",
    s!"window {vault.vault.hotMaxPerWindow} sat per {vault.vault.hotWindowSecs} s on each guardian",
    "unsigned: the user key signs both before spend submit"])

/-- One vault output that consolidates the chosen coins. -/
def planRefresh (vault : Sealed) (coins : List Coin) (fee : Nat) (out : String) : Run String := do
  let funds := total coins
  unless fee < funds do throw "the fee takes the whole value"
  feeCap fee funds
  let refresh ← packet vault coins [(vault.script, funds - fee)]
  attempt (IO.FS.createDirAll out) s!"cannot create {out}"
  writeText s!"{out}/request.json" (requestFile vault "refresh" [("refresh", refresh.text)])
  return (← write out "refresh.psbt" refresh) ++ s!"\n{review}\nunsigned: the user key signs it before refresh submit"

private def userSigned (vault : Sealed) (packet : Packet) (what : String) : Run Unit := do
  let user ← hexBytes vault.vault.template.userKey 33 "user key"
  for index in [:packet.tx.inputs.size] do
    unless ← packet.signedBy index user do throw s!"{what}: input {index} lacks the user's signature"

def unixNow : IO Nat :=
  return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

inductive Kind where
  | spend (escape : String) (pin : ByteArray)
  | refresh

/-- WIR-21: the request in canonical member order, signed by the coordinator key over the
    tagged digest of its fields. The body holds the PIN and is wiped by the caller. The PIN is
    only ever copied into exact-size byte arrays that are wiped, never into a string. -/
def requestBody (vault : Sealed) (key : Node.Secret.Key) (primary : String) (kind : Kind)
    (expiry : Nat) : Run ByteArray := do
  let some random ← Node.Secret.randomBytes 32 | throw "no randomness for the nonce"
  let nonce := hexEncode random
  let version := vault.manifest.policyVersion.toNat
  let framed := fun (text : String) => Encoding.framed text.toUTF8
  let (code, name, middle) : UInt8 × String × List ByteArray := match kind with
    | .spend escape pin => (1, "spend", [framed escape, Encoding.le 4 pin.size, pin])
    | .refresh => (2, "refresh", [])
  let message := Node.Secret.joined ([vault.vault.walletId, Encoding.le 4 Encoding.wireRevision, ⟨#[code]⟩,
    framed primary] ++ middle ++ [framed nonce, Encoding.le 8 expiry, Encoding.le 4 version])
  -- The message holds the PIN. It is hashed, signed over and wiped in this order, in IO.
  let signed ← attempt (Node.Secret.withBytes message fun message =>
    Node.TaggedHash.withTaggedHash "btc-policy/coord-request/v0" message fun digest =>
      Node.Secret.signDigest key digest) "the request digest could not be computed"
  let some signature := signed | throw "the coordinator key did not sign"
  let head := s!"\{\"{name}\":\{\"{name}\":{Json.quote primary}"
  let tail := s!",\"nonce\":\"{nonce}\",\"expiry\":{expiry},\"policy_version\":{version}," ++
    s!"\"coord_sig\":\"{hexEncode signature}\"}}"
  match kind with
  | .spend escape pin =>
    attempt (Node.Secret.withBytes (Node.Secret.quoteJson pin) fun quoted => pure (Node.Secret.joined
      [head.toUTF8, s!",\"escape\":{Json.quote escape},\"pin\":".toUTF8, quoted, tail.toUTF8]))
      "the request could not be written"
  | .refresh => return (head ++ tail).toUTF8

/-- `CHN-26`: the id every guardian gives this request. -/
def commitmentId (vault : Sealed) (packet : Packet) (expiry : Nat) : Run String := do
  let amounts := (List.range packet.tx.inputs.size).mapM fun index => (packet.utxo index).map (·.amount)
  let funds := (← need amounts "an input lacks its witness UTXO").sum
  let tx := CoreTransaction.unpack packet.tx
  let paid := (tx.outputs.map (·.amount)).sum
  unless paid ≤ funds do throw s!"the outputs pay {paid} sat and the inputs hold {funds} sat"
  return hexEncode (Encoding.be 32 (CoreTransaction.commitmentHash {
    wallet := Encoding.bigValue vault.vault.walletId, policyVersion := vault.manifest.policyVersion.toNat,
    unsigned := tx, fee := funds - paid, expiry }))

/-- `OPR-54`: one line is added before the first request byte, so no poll can meet a commitment of
    this coordinator that the journal does not hold yet. -/
private def record (path id : String) : Run Unit := do
  attempt (do
    let known ← if ← System.FilePath.pathExists path then IO.FS.readBinFile path else pure .empty
    let start := if known.data.back?.all (· == 10) then "" else "\n"
    let file ← IO.FS.Handle.mk path .append
    file.putStr s!"{start}{id}\n"
    file.flush) s!"nothing was sent: cannot write the journal {path} (without --journal the request is sent unrecorded)"

/-- The members passed over so far, for the final message. -/
private def passedOver (silent other : List Nat) : String :=
  let parts := [("no answer", silent), ("another commitment id", other)].filter (!·.2.isEmpty)
  if parts.isEmpty then "" else " after " ++ " and ".intercalate (parts.map fun (what, nodes) => s!"{what} from {nodes}")

/-- API-16: the same signed body, nonce included, goes to the members in turn until one
    gives a policy answer. A member that is down, cut off or poisoned is passed over, and so is
    one that accepts another commitment id (`OPR-49`). -/
def submit (net : Net) (body : ByteArray) (first : Nat) (expected : String) : Run String := do
  let count := net.vault.nodes.length
  let mut silent : List Nat := []
  let mut other : List Nat := []
  for offset in [:count] do
    let index := (first + offset) % count
    let some (200, reply) ← net.exchange index "POST" "/sign" body
      | silent := silent ++ [index]
    let passed := passedOver silent other
    let value ← Json.parse ((String.fromUTF8? reply).getD "") s!"the reply of node {index}{passed}"
    if let some row := Json.field value "accepted" then
      if (Json.field row "commitment_id").bind Json.text != some expected then
        other := other ++ [index]
        continue
      return s!"node {index} accepted{passed}\ncommitment_id {expected}\n" ++
        s!"first_seen {← Json.num row "first_seen"}\nremaining_secs {← Json.num row "remaining_secs"}"
    let row ← need (Json.field value "refusal") s!"node {index} gave neither an acceptance nor a refusal{passed}"
    let part := fun name => ((Json.field row name).bind Json.text).getD "-"
    throw s!"node {index} refused{passed}: {part "code"} check {part "check"} detail {part "detail"}"
  if other.isEmpty then throw s!"no guardian answered: {silent}"
  throw s!"no guardian accepted commitment_id {expected}{passedOver silent other}; the request may have been delivered"

/-- The PIN is one line of standard input, read with the terminal echo off. -/
private def withPin (use : ByteArray → Run α) : Run α := do
  let some pin ← Node.Secret.readSecretLine | throw "the PIN must be one line of 1 to 63 bytes"
  try
    unless pin.validateUTF8 do throw "the PIN must be text"
    use pin
  finally Node.Secret.wipe pin

/-- Where a submitting command starts, how long its request lives, and the journal that
    records each commitment this coordinator asked for. -/
structure Route where
  first : Nat := 0
  validSecs : Option Nat := none
  journal : Option String := none

private def send (vault : Sealed) (key : Node.Secret.Key) (packet : Packet) (kind : Kind)
    (route : Route) : Run String := do
  let ⟨first, validSecs, journal⟩ := route
  let validSecs ← match validSecs with
    | some secs => pure secs
    | none => pure ((← vault.localNumber "max_commitment_age_secs") - 30)
  let net ← Net.open vault (some key)
  let expiry := (← unixNow) + validSecs
  let id ← commitmentId vault packet expiry
  let body ← requestBody vault key packet.text kind expiry
  try
    if let some path := journal then record path id
    submit net body first id
  finally Node.Secret.wipe body

def submitSpend (vault : Sealed) (key : Node.Secret.Key) (hotPath escapePath : String) (save : Option String)
    (route : Route) : Run String := do
  let hot ← Packet.read hotPath
  let escape ← Packet.read escapePath
  userSigned vault hot hotPath
  userSigned vault escape escapePath
  if let some path := save then
    writeText path (requestFile vault "spend" [("spend", hot.text), ("escape", escape.text)])
  withPin fun pin => send vault key hot (.spend escape.text pin) route

def submitRefresh (vault : Sealed) (key : Node.Secret.Key) (path : String) (route : Route) : Run String := do
  let refresh ← Packet.read path
  userSigned vault refresh path
  send vault key refresh .refresh route

/-- The saved pair again, with a fresh nonce, under the PIN now typed. Under the Duress PIN
    the guardians arm, and their answer is the one a Normal PIN gets. -/
def freeze (vault : Sealed) (key : Node.Secret.Key) (saved : String) (route : Route) : Run String := do
  let value ← Json.parse (← readText saved) saved
  let pair ← need (Json.field value "spend") s!"{saved} is not a saved spend request"
  unless (Json.field pair "wallet_id").bind Json.text == some (hexEncode vault.vault.walletId) do
    throw s!"{saved} is a request of another vault"
  let hot ← Packet.ofText (← Json.str pair "spend") saved
  let escape ← Json.str pair "escape"
  withPin fun pin => send vault key hot (.spend escape pin) route

end Operator.Coordinator
