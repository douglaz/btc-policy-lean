import Operator.Client
import Operator.Record
import Node.Wire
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
  -- `CHN-18`: a spend always returns change to the vault. `OPR-51` watches that output.
  unless charge < funds do
    throw s!"the chosen coins hold {funds} sat: this spend takes {charge} sat and must leave change for the vault"
  feeCap fee funds
  feeCap escapeFee funds
  let change := funds - charge
  let spend ← packet vault coins [(← scriptAt hot hotIndex, amount), (vault.script, change)]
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

/-- The JSON of a request around its PIN, in canonical member order: all before the PIN's value and all
    after it. A Refresh has no PIN, and the two parts are its whole text. -/
private def frame (vault : Sealed) (primary : String) (escape : Option String) (nonce : String) (expiry : Nat)
    (signature : String) : String × String :=
  let name := if escape.isSome then "spend" else "refresh"
  (s!"\{\"{name}\":\{\"{name}\":{Json.quote primary}" ++
      (escape.map fun escape => s!",\"escape\":{Json.quote escape},\"pin\":").getD "",
    s!",\"nonce\":\"{nonce}\",\"expiry\":{expiry},\"policy_version\":{vault.manifest.policyVersion.toNat}," ++
      s!"\"coord_sig\":\"{signature}\"}}")

/-- `OPR-46`: the largest request these transactions can make must fit a guardian's body limit (`API-4`)
    and the sealed channel envelope (`NCH-43`). -/
private def fits (vault : Sealed) (primary : String) (escape : Option String) : Run Unit := do
  let size := fun (nonce signature pin : Nat) =>
    let zeros := fun count => String.ofList (List.replicate count '0')
    let (before, after) := frame vault primary escape (zeros nonce) (2 ^ 64 - 1) (zeros signature)
    before.utf8ByteSize + after.utf8ByteSize + if escape.isSome then pin + 2 else 0
  unless size 64 144 (6 * 64) ≤ Node.Wire.maxBodyBytes &&
      Node.Framing.padLength escape.isSome (size 0 0 0) ≤ Node.Framing.maxPayload vault.vault.maxMsgBytes.toNat do
    throw "the request would be larger than a guardian takes: plan it over fewer coins"

/-- WIR-21: the request in canonical member order, signed by the coordinator key over the
    tagged digest of its fields. The body holds the PIN and is wiped by the caller. The PIN is
    only ever copied into exact-size byte arrays that are wiped, never into a string. -/
def requestBody (vault : Sealed) (key : Node.Secret.Key) (primary : String) (escape : Option String)
    (pin : ByteArray) (expiry : Nat) : Run ByteArray := do
  let some random ← Node.Secret.randomBytes 32 | throw "no randomness for the nonce"
  let nonce := hexEncode random
  let framed := fun (text : String) => Encoding.framed text.toUTF8
  let (code, middle) : UInt8 × List ByteArray := match escape with
    | some escape => (1, [framed escape, Encoding.le 4 pin.size, pin])
    | none => (2, [])
  let message := Node.Secret.joined ([vault.vault.walletId, Encoding.le 4 Encoding.wireRevision, ⟨#[code]⟩,
    framed primary] ++ middle ++
    [framed nonce, Encoding.le 8 expiry, Encoding.le 4 vault.manifest.policyVersion.toNat])
  -- The message holds the PIN. It is hashed, signed over and wiped in this order, in IO.
  let signed ← attempt (Node.Secret.withBytes message fun message =>
    Node.TaggedHash.withTaggedHash "btc-policy/coord-request/v0" message fun digest =>
      Node.Secret.signDigest key digest) "the request digest could not be computed"
  let some signature := signed | throw "the coordinator key did not sign"
  let (before, after) := frame vault primary escape nonce expiry (hexEncode signature)
  if escape.isNone then return (before ++ after).toUTF8
  attempt (Node.Secret.withBytes (Node.Secret.quoteJson pin) fun quoted => pure (Node.Secret.joined
    [before.toUTF8, quoted, after.toUTF8])) "the request could not be written"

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

/-- `API-13`: every refusal code. -/
private def refusalCodes : List String :=
  ["WRONG_DESCRIPTOR", "UNKNOWN_INPUT", "DEST_NOT_ALLOWED", "CHANGE_NOT_DERIVABLE", "FEE_EXCEEDS_CAP", "BAD_SIGHASH",
   "USER_SIG_INVALID", "COMMITMENT_EXPIRED", "PSBT_INCONSISTENT", "BAD_PIN", "FRAUD_SUSPECTED", "COORD_AUTH_INVALID",
   "NONCE_REPLAYED", "COORD_NONCE_CAPACITY", "CANDIDATE_CAPACITY", "EXPIRY_TOO_SHORT", "REFRESH_TOO_SOON",
   "REFRESH_FEE_EXCEEDS_CAP", "REFRESH_SUBORDINATED", "HOT_BUDGET_EXCEEDED", "HOT_VELOCITY_EXCEEDED", "HISTORY_CAPACITY"]

private def replayed : String := "refusal NONCE_REPLAYED"

/-- What an attempt was, when it was no acceptance of `expected`. `API-16`: nothing else of a reply is
    kept, because a hostile guardian can write the PIN into any text or number of it. -/
private def acceptance (expected : String) (reply : Option (Nat × ByteArray)) : Except String Unit := do
  let some (status, bytes) := reply | throw "no answer"
  unless status == 200 do throw (httpFailure status)
  let unreadable := "an unreadable reply"
  let some text := String.fromUTF8? bytes | throw unreadable
  let .ok value := StrictJson.parse text | throw unreadable
  if let some row := Json.field value "accepted" then
    if (Json.field row "commitment_id").bind Json.text != some expected then throw "another commitment id"
    return
  let code := ((Json.field value "refusal").bind (Json.field · "code")).bind Json.text
  let some code := code.filter refusalCodes.contains | throw unreadable
  throw s!"refusal {code}"

/-- Reads the reply here and wipes it. The call is not inlined, so the reading ends before the wipe. -/
@[noinline] private def judge (expected : String) (reply : Option (Nat × ByteArray)) : BaseIO (Except String Unit) :=
  pure (acceptance expected reply)

/-- What the offer of one request came to. No part of the request or of a reply is in it. -/
private structure Delivery where
  id : String
  accepted : Option Nat := none
  /-- The members that did not accept, with what each attempt was. -/
  passed : List (String × Nat) := []
  /-- `OPR-49`: an attempt may have delivered the request. It never becomes false again. -/
  possible : Bool := false
  /-- The monotonic end of the watch, in milliseconds. -/
  watchUntil : Nat

/-- The members passed over, as the report names them. -/
private def passedOver (passed : List (String × Nat)) : String :=
  let parts := (passed.map (·.1)).eraseDups.map fun what =>
    s!"{what} from {((passed.filter (·.1 == what)).map (·.2)).eraseDups}"
  if parts.isEmpty then "" else " after " ++ " and ".intercalate parts

/-- `API-16`, `OPR-48`, `OPR-49`: the same signed body, nonce included, goes to the members' endpoints in
    turn until one accepts this commitment. Any other outcome goes on to the next endpoint, except a
    replayed nonce once an earlier attempt may have delivered the request: then a guardian has it. A member
    that refused is not asked again over its other endpoints: it would answer that with a replayed nonce,
    which would keep the request from the members after it. An attempt ends at 60 seconds or at `deadline`,
    and none starts after it. Nothing here can fail: whatever happens, the caller learns of the delivery. -/
private def offer (net : Net) (body : ByteArray) (first deadline : Nat) (start : Delivery) : BaseIO Delivery := do
  let count := net.vault.nodes.length
  let mut state := start
  let mut refused := none
  let members := (List.range count).map fun offset => (first + offset) % count
  for (index, endpoint) in members.flatMap fun index => (net.endpoints index).map (index, ·) do
    if refused == some index then continue
    let now ← IO.monoMsNow
    if deadline ≤ now then
      state := { state with passed := state.passed ++ [("no time left", index)] }
      continue
    let (received, reply) ← net.offer index endpoint "POST" "/sign" body (min 60000 (deadline - now)) 65536
    let outcome ← judge state.id reply
    if let some (_, bytes) := reply then Node.Secret.wipe bytes
    let earlier := state.possible
    state := { state with possible := earlier || received }
    match outcome with
    | .ok () => return { state with accepted := some index }
    | .error what =>
      state := { state with passed := state.passed ++ [(what, index)] }
      if earlier && what == replayed then break
      if begins what "refusal " then refused := some index
  return state

/-- The `combine_slack_secs` of member `index`'s sealed template. A template states no default. -/
private def combineSlack (vault : Sealed) (index : Nat) : Run Nat := do
  let name := s!"node-{index}.toml"
  let doc ← need (Node.Toml.parse (← readArtifact s!"{vault.directory}/{name}" name)).toOption s!"{name} does not parse"
  match doc.top.find? (·.1 == "combine_slack_secs") with
  | some (_, .number value) => need value.toNat? s!"{name} states no whole number"
  | _ => return S25.Figures.defaultCombineSlack

/-- `OPR-47`: what to say of a watch grace below the longest combine slack plus the time between two polls,
    where the sealed templates show it. A guardian can be configured otherwise, so this refuses nothing. -/
def shortGrace (vault : Sealed) (graceSecs : Nat) : Run (Option String) := do
  let mut longest := 0
  for index in List.range vault.nodes.length do
    if let .ok (.ok slack) := ← (combineSlack vault index).run.toBaseIO then longest := max longest slack
  if longest == 0 || longest + 60 ≤ graceSecs then return none
  return some (s!"warning: --watch-grace-secs {graceSecs} is below {longest + 60}, the longest combine_slack_secs of the " ++
    s!"sealed templates ({longest}) and the 60 s between two polls: the watch can end before a late broadcast")

/-- The PIN is one line of standard input, read with the terminal echo off. It is wiped when `use` ends. -/
private def withPin (use : ByteArray → Run α) : Run α := do
  let some pin ← Node.Secret.readSecretLine "PIN: " | throw "the PIN must be one line of 1 to 63 bytes"
  try
    unless pin.validateUTF8 do throw "the PIN must be text"
    use pin
  finally Node.Secret.wipe pin

/-- What every submitting command is given beside its transactions. The key and the chain access are
    actions: the key is opened after the PIN and dropped before the first request byte (`OPR-19`), and the
    access is read again for each poll, because Bitcoin Core writes a new cookie when it starts. -/
structure Route where
  key : Run Node.Secret.Key
  core : Run Core
  journal : String
  first : Nat := 0
  graceSecs : Nat

/-- The transactions of one request as a guardian takes them, once the operator's checks passed. -/
private structure Approved where
  primary : Packet
  escape : Option Packet := none
  display : String
  /-- The output the watch looks for, which pays the vault. -/
  vout : Nat
  output : TxOutput

/-- `OPR-46`: a full parent that a signer left in an input must be the one the input names. A guardian
    takes none, so it goes no further. -/
private def withoutParents (packet : Packet) (what : String) : Run Packet := do
  for (map, index) in packet.inputs.zipIdx do
    for entry in map do
      if entry.type != 0 then continue
      let proved : Option Unit := do
        let input ← packet.tx.inputs[index]?
        let parent ← (Node.Backend.parseRaw entry.value (keepStacks := false)).toOption
        guard (Node.BackendJson.le 32 parent.id == input.txid)
        guard (packet.utxo index == some (← parent.tx.outputs[input.vout]?))
      unless proved.isSome do throw s!"{what}: input {index} carries a previous transaction that is not its own"
  return { packet with inputs := packet.inputs.map (·.filter (·.type != 0)) }

/-- `OPR-45`: the signed transactions checked as a signer checks them, with the user's signature on every
    input. The offline validator reads no signature, so it is given the packets without them. -/
private def approve (vault : Sealed) (primary : Packet × String) (escape : Option (Packet × String)) : Run Approved := do
  let read := fun (given : Packet × String) => withoutParents given.1 given.2
  let bare := fun (packet : Packet) =>
    Packet.text { packet with inputs := packet.inputs.map (·.filter (·.type != 2)) }
  let spend ← read primary
  let sweep ← escape.mapM read
  let arm := match sweep with
    | some sweep => RequestArm.spend (bare spend) (bare sweep)
    | none => .refresh (bare spend)
  let group ← match validateRequest vault.vault arm with
    | .ok group => pure group
    | .error reason => throw s!"{primary.2}: {reason.code}: {reason.explanation}"
  userSigned vault spend primary.2
  if let (some sweep, some (_, what)) := (sweep, escape) then userSigned vault sweep what
  let vout := if escape.isSome then 1 else 0
  if escape.isNone && spend.tx.outputs.size != 1 then throw s!"{primary.2}: a Refresh has exactly one output"
  let some output := spend.tx.outputs[vout]?.filter (·.script == vault.script)
    | throw s!"{primary.2}: output {vout} does not pay the vault, so the watch could not see this transaction"
  fits vault spend.text (sweep.map (·.text))
  return { primary := spend, escape := sweep, display := group.display, vout, output }

private def write? (stream : IO IO.FS.Stream) (text : String) : BaseIO Bool := do
  let written ← (do
    let stream ← stream
    stream.putStr text
    stream.flush : IO Unit).toBaseIO
  return written.isOk

/-- `OPR-51`, word for word. -/
private def warning : String :=
  "delivery may already have happened; terminating ingress/watch is NOT proof the transaction did not/will not " ++
  "broadcast; the change may already be spent; NEVER reissue without an independent chain check.\n"

private def noDelivery : String :=
  "DEFINITE NO DELIVERY: no /sign request byte was written; the earlier pre-ingress warning does not apply to this batch\n"

/-- `OPR-47`: the credential signs one request for one reading of the two clocks and is dropped when this
    returns. `expiryAt` gives the expiry for the wall clock. The delivery is the state before any attempt. -/
private def build (vault : Sealed) (route : Route) (approved : Approved) (pin : ByteArray)
    (expiryAt : Nat → Nat) : Run (Net × ByteArray × Nat × Nat × Nat × Delivery) := do
  let key ← route.key
  let wall ← unixNow
  let start ← IO.monoMsNow
  let expiry := expiryAt wall
  unless wall < expiry && expiry < 2 ^ 64 do throw "the request has expired, or its expiry is out of range: nothing was sent"
  let deadline := start + (expiry - wall) * 1000
  let net ← Net.open vault (some key)
  let id ← commitmentId vault approved.primary expiry
  let body ← requestBody vault key approved.primary.text (approved.escape.map (·.text)) pin expiry
  return (net, body, wall, expiry, deadline, { id, watchUntil := deadline + route.graceSecs * 1000 })

/-- `OPR-43`, from the credential to the last attempt. A refusal here sent nothing. The body is wiped when
    this returns, before anything is reported or watched. -/
private def deliver (vault : Sealed) (route : Route) (approved : Approved) (pin : ByteArray)
    (expiryAt : Nat → Nat) (keep : Nat → Run Unit := fun _ => pure ()) : Run Delivery := do
  let (net, body, wall, expiry, deadline, start) ← build vault route approved pin expiryAt
  try
    unless body.size ≤ Node.Wire.maxBodyBytes do throw "the request is larger than a guardian takes: nothing was sent"
    keep expiry
    let points := approved.primary.tx.inputs.toList.map fun input => input.txid ++ Encoding.le 4 input.vout
    Record.add route.journal {
      id := start.id, txids := (approved.primary :: approved.escape.toList).map (·.txid)
      display := approved.display, time := wall, outpoints := approved.escape.map fun _ => points }
    unless ← write? IO.getStderr warning do throw "nothing was sent: the warning could not be written"
    offer net body route.first deadline start
  finally Node.Secret.wipe body

/-- Writes to standard error once delivery is possible. A failure is remembered and stops nothing: it
    makes the exit 1 whatever the watch sees (`OPR-51`). -/
private def say (failed : IO.Ref Bool) (text : String) : BaseIO Unit := do
  unless ← write? IO.getStderr text do failed.set true

/-- One `gettxout` of the watched output: whether it is there with its exact value and script. An error is
    neither. -/
private def poll (route : Route) (approved : Approved) : BaseIO (Option Bool) := do
  let ask : Run Bool := do
    let row ← (← route.core).call "gettxout" s!"\"{approved.primary.txid}\",{approved.vout},true"
    if row matches .null then return false
    let output : Node.BackendJson.Read TxOutput := do
      return ⟨← Node.BackendJson.field row "value" >>= Node.BackendJson.amount,
        ← Node.BackendJson.field row "scriptPubKey" >>= (Node.BackendJson.field · "hex") >>= Node.BackendJson.hex⟩
    return (← read output "gettxout") == approved.output
  match ← ask.run.toBaseIO with
  | .ok (.ok seen) => return some seen
  | _ => return none

/-- `OPR-51`: one poll a minute until the exact output appears, and one last poll at the deadline or after
    it. Nothing else ends the watch. -/
private def watch (route : Route) (approved : Approved) (deadline : Nat) (failed : IO.Ref Bool) : BaseIO Bool := do
  let mut told := none
  repeat
    let started ← IO.monoMsNow
    let seen ← poll route approved
    if seen == some true then return true
    if deadline ≤ started then return false
    if told != some seen then
      say failed (if seen.isSome then "watch: the transaction is not on this Bitcoin Core yet; asking once a minute\n"
        else "watch: Bitcoin Core gave no usable answer; asking once a minute\n")
      told := some seen
    IO.sleep (min deadline (started + 60000) - (← IO.monoMsNow)).toUInt32
  return false

/-- Reports the delivery and watches for the transaction. `label` names the batch. True only when the
    transaction was observed. -/
private def settle (route : Route) (approved : Approved) (delivery : Delivery) (label : String)
    (failed : IO.Ref Bool) (undelivered := "") : BaseIO Bool := do
  unless delivery.possible do
    say failed (noDelivery ++ s!"{label}no-delivery{passedOver delivery.passed}: a new command may be started once " ++
      s!"the connection to the guardians is repaired, or with more time where none was left{undelivered}\n")
    return false
  say failed (match delivery.accepted with
    | some index => s!"node {index} accepted{passedOver delivery.passed}\ncommitment_id {delivery.id}\n"
    | none => s!"no guardian accepted{passedOver delivery.passed}; the request may have been delivered\n" ++
        s!"commitment_id {delivery.id}\n")
  say failed (warning ++ "watching your own Bitcoin Core for the transaction\n")
  if ← watch route approved delivery.watchUntil failed then
    unless ← write? IO.getStdout (s!"{label}observed: the transaction is broadcast, and its output {approved.vout} " ++
        s!"returns {approved.output.amount} sat to the vault. Broadcast is not confirmation\n") do failed.set true
    return true
  let refused := delivery.passed.all fun (what, _) => begins what "refusal "
  say failed (s!"{label}{if delivery.accepted.isNone && refused then "refused" else "inconclusive"}: the watch ended " ++
    "without seeing the transaction\n" ++ warning)
  return false

/-- `OPR-44`, `OPR-45`: what will be sent is shown, and only the exact word goes on. -/
private def confirmed (approved : Approved) : Run Unit := do
  unless ← write? IO.getStdout approved.display do throw "the display could not be written: nothing was sent"
  unless ← write? IO.getStderr "Type SPEND to authorize:" do throw "the prompt could not be written: nothing was sent"
  unless ← Node.Secret.confirmLine "SPEND" do throw "not confirmed: nothing was sent"

private def sendSpend (vault : Sealed) (route : Route) (approved : Approved) (expiryAt : Nat → Nat)
    (keep : Nat → Run Unit := fun _ => pure ()) (undelivered := "") : Run Bool := do
  let delivery ← withPin fun pin => deliver vault route approved pin expiryAt keep
  let failed ← IO.mkRef false
  let observed ← settle route approved delivery "" failed undelivered
  return observed && !(← failed.get)

/-- True when the transaction was observed and every report was written. -/
def submitSpend (vault : Sealed) (route : Route) (hotPath escapePath : String) (validSecs : Nat)
    (save : Option String) : Run Bool := do
  let approved ← approve vault (← Packet.read hotPath, hotPath) (some (← Packet.read escapePath, escapePath))
  confirmed approved
  let some path := save | sendSpend vault route approved (· + validSecs)
  -- The pair is saved here, and its expiry once the clock is read: an unfinished file is refused by `freeze`.
  let file ← attempt (IO.FS.Handle.mk path .writeNew) s!"cannot make the new file {path}"
  let put := fun text => attempt (do file.putStr text; file.flush) s!"cannot write {path}"
  let pair := [("wallet_id", hexEncode vault.vault.walletId), ("spend", approved.primary.text),
    ("escape", (approved.escape.map (·.text)).getD "")]
  let send := do
    put ("{\n  \"spend\": " ++ Json.object (pair.map fun (name, value) => (name, Json.quote value)) "  " ++ ",\n")
    sendSpend vault route approved (· + validSecs) fun expiry => put s!"  \"expiry\": {expiry}\n}\n"
  -- A failure here sent nothing. The new file goes, so that the same command can run again.
  tryCatch send fun reason => do
    let _ ← (IO.FS.removeFile path).toBaseIO
    throw reason

/-- `OPR-90`: the saved pair again, with its own expiry and a fresh nonce, under the PIN now typed. A
    guardian that holds the pair stages this request under its own reading of the PIN. -/
def freeze (vault : Sealed) (route : Route) (saved : String) : Run Bool := do
  let other := "send the signed pair as a new request through spend submit"
  let value ← need (StrictJson.parse (← readText saved)).toOption s!"{saved} is not a finished saved request: {other}"
  let pair ← need (Json.field value "spend") s!"{saved} is not a saved spend request"
  unless (Json.field pair "wallet_id").bind Json.text == some (hexEncode vault.vault.walletId) do
    throw s!"{saved} is a request of another vault"
  let expiry ← need ((Json.field value "expiry").bind Json.nat) s!"{saved} states no expiry: {other}"
  let approved ← approve vault (← Packet.ofText (← Json.str pair "spend") saved, saved)
    (some (← Packet.ofText (← Json.str pair "escape") saved, saved))
  unless (← unixNow) < expiry do throw s!"the request in {saved} has expired: {other}"
  confirmed approved
  sendSpend vault route approved (fun _ => expiry) (undelivered :=
    ". Nothing was frozen: the saved spend may still be pending and go out. Send the freeze again")

/-- `OPR-65`: each batch is its own request. The next one goes out only when the one before it was
    observed, and the first that was not leaves the others unsent. -/
def submitRefresh (vault : Sealed) (route : Route) (paths : List String) (validSecs : Nat) : Run Bool := do
  if paths.isEmpty then throw "refresh submit needs at least one --psbt"
  let failed ← IO.mkRef false
  let mut going := true
  for (path, index) in paths.zipIdx 1 do
    let label := if paths.length == 1 then "" else s!"batch {index} of {paths.length}: "
    if !going then
      say failed s!"{label}unsent\n"
      continue
    let sent : Run (Approved × Delivery) := do
      let approved ← approve vault (← Packet.read path, path) none
      unless ← write? IO.getStdout approved.display do throw "the display could not be written: nothing was sent"
      return (approved, ← deliver vault route approved .empty (· + validSecs))
    match ← sent.run.toBaseIO with
    | .ok (.ok (approved, delivery)) => going ← settle route approved delivery label failed
    | .ok (.error reason) =>
      say failed s!"{label}locally refused: {reason}\n"
      going := false
    | .error _ =>
      say failed s!"{label}locally refused\n"
      going := false
  return going && !(← failed.get)

end Operator.Coordinator
