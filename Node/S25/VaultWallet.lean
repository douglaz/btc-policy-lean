import Node.Supervisor
import Verifier.SHA256

/-! The node's own watch-only descriptor wallet for the vault script (`WTC-6` to `WTC-9`).

    The wallet is created blank, watch-only, descriptor-based and not loaded on startup, under a
    name hashed from the node's identity and the vault script. Its import has stages, and a later
    attempt goes on from what the wallet itself records. First comes the plan: a settled block and
    a birthday no later than any vault output a reorg above that block could make live. Then
    `raw(<script>)`, the descriptor the cold scan reads, is registered from now on. Then the
    history is proved in ranges of at most 144 blocks, with a checkpoint after each. Last comes an
    inert `raw(OP_RETURN …)` completion marker that names the settled block.

    The plan and the checkpoints are the label of the vault script's address, so they live and die
    with the wallet and are not among its descriptors. A read is one unspent listing
    (`listunspent`), a check that no coin is locked (`listlockunspent`) and a since-block
    reconciliation (`listsinceblock`) at one tip. -/

namespace Node.VaultWallet

open Http BackendJson Rpc Verifier Supervisor

/-- `WTC-7`'s settled depth. -/
def settledDepth : Nat := 10

/-- `WTC-7`'s longest history range. -/
def rangeLimit : Nat := 144

/-- Core's grace in seconds for block times: a wallet follows every block whose chain time is no
    older than its descriptor's time less this. -/
def timeGrace : Nat := 7200

structure Handle where
  name : String
  owner : ByteArray
  script : ByteArray

/-- The wallet name and marker owner: a hash of the node's wallet id, node id and script. -/
def Handle.create (walletId : ByteArray) (node : Nat) (script : ByteArray) : Handle :=
  let digest := sha256 ("btc-policy/vault-wallet/v1".toUTF8 ++ walletId ++ le 4 node ++ script)
  let owner := digest.extract 0 16
  ⟨"btc-policy-vault-" ++ hexEncode owner, owner, script⟩

def descriptor (script : ByteArray) : String := s!"raw({hexEncode script})"

private def markerTag : ByteArray := "BPVW".toUTF8

/-- The settled block and birthday an import covered, as one inert output script. -/
def marker (owner : ByteArray) (height hash birthday : Nat) : ByteArray :=
  let payload := markerTag ++ owner ++ le 4 height ++ le 32 hash ++ le 4 birthday
  ⟨#[0x6a, payload.size.toUInt8]⟩ ++ payload

structure Marker where
  settled : Backend.Anchor
  birthday : Nat

def readMarker (owner script : ByteArray) : Option Marker := do
  guard (script.size == 62 && script.data[0]? == some 0x6a && script.data[1]? == some 60)
  guard (script.extract 2 6 == markerTag && script.extract 6 22 == owner)
  return ⟨⟨fromLE (script.extract 22 26), fromLE (script.extract 26 58)⟩, fromLE (script.extract 58 62)⟩

/-- The script of a `raw(<hex>)` descriptor, its checksum dropped. -/
def rawScript (desc : String) : Option ByteArray := do
  let body := desc.toList.takeWhile (· != '#')
  guard (body.take 4 == "raw(".toList && body.getLast? == some ')')
  hexDecode (String.ofList (body.drop 4).dropLast)

/-- An import's plan and how far its history is proved, newest checkpoint first. The history is
    contiguous from the birthday. -/
structure Plan where
  settled : Backend.Anchor
  birthday : Nat
  proved : List Backend.Anchor := []
  deriving BEq, Repr

private def planTag : String := "btc-policy-import/1"

private def anchorText (anchor : Backend.Anchor) : String := s!"{anchor.height}:{display anchor.hash}"

private def readAnchor (text : String) : Option Backend.Anchor := do
  let [height, id] := text.splitOn ":" | none
  return ⟨← height.toNat?, ← (hash (.string id)).toOption⟩

/-- The label: the tag, the owner hash that binds it to this wallet and script, and the plan. -/
def Plan.text (plan : Plan) (owner : ByteArray) : String :=
  " ".intercalate ([planTag, hexEncode owner, toString plan.birthday, anchorText plan.settled] ++
    plan.proved.map anchorText)

def Plan.read (owner : ByteArray) (text : String) : Option Plan := do
  let tag :: name :: birthday :: settled :: proved := text.splitOn " " | none
  guard (tag == planTag && name == hexEncode owner)
  return ⟨← readAnchor settled, ← birthday.toNat?, ← proved.mapM readAnchor⟩

/-- A new checkpoint replaces one less than a full range above the next older one, so the list
    stays short and still reaches back past any likely reorg. -/
def Plan.advance (plan : Plan) (done : Backend.Anchor) : Plan :=
  let older := match plan.proved with
    | last :: before :: rest => if last.height < before.height + rangeLimit then before :: rest else plan.proved
    | proved => proved
  { plan with proved := done :: older.take 15 }

private def quoted (text : String) : String := "\"" ++ text ++ "\""

/-- Whether the block is on the active chain at its height. -/
def active (c : Client) (anchor : Backend.Anchor) : Call Bool :=
  return (← Backend.blockHash c anchor.height) == some anchor.hash

/-- One wallet's work: how it reaches the backend, and what its retries remember. -/
structure Worker where
  client : Client
  handle : Handle
  pace : IO.Ref Pace
  halted : IO Bool := pure false
  report : Phase → IO Unit := fun _ => pure ()

private def Worker.long (w : Worker) (op : Long) : Call J := do
  let reply ← attempt w.client w.pace op w.report w.halted
  w.pace.set {}
  return reply

/-- `WTC-7`: creates the wallet, or loads the one this node made before. -/
private def Worker.openWallet (w : Worker) : Call Unit := do
  try Backend.createWallet w.client w.handle.name
  catch
    | .rpc (-4) =>
      try discard <| w.long (.load w.handle.name)
      catch
        | .rpc (-35) => pure ()
        | e => throw e
    | e => throw e

/-- `WTC-8`: a wallet with private keys enabled is refused, and one that is scanning is not read:
    the scan may be one whose reply was lost. -/
private def checkInfo (c : Client) (h : Handle) : Call Unit := do
  let info ← call c "getwalletinfo" "" h.name
  unless !(← liftExcept (field info "private_keys_enabled" >>= bool)) &&
      (← liftExcept (field info "descriptors" >>= bool)) do
    throw .malformed
  unless (← liftExcept (field info "scanning")) matches .bool false do throw .internal

/-- What the wallet holds: the time the vault descriptor is registered from, when it is in, and
    the markers. Any other descriptor is a refusal. -/
private def contents (c : Client) (h : Handle) : Call (Option Nat × List Marker) := do
  let reply ← call c "listdescriptors" "" h.name
  let rows ← liftExcept (field reply "descriptors" >>= array)
  let mut vault := none
  let mut markers := []
  for row in rows do
    let some script := rawScript (← liftExcept (field row "desc" >>= str)) | throw .malformed
    if script == h.script then vault := some (← liftExcept (field row "timestamp" >>= nat))
    else if let some m := readMarker h.owner script then markers := m :: markers
    else throw .malformed
  return (vault, markers)

private def anchored (c : Client) (markers : List Marker) : Call Bool :=
  markers.anyM (active c ·.settled)

/-- A usable wallet, or why a read supplies nothing. -/
inductive Standing where
  | usable
  /-- It holds markers and none of their blocks is active: `WTC-9`'s repair. -/
  | unseated
  /-- Its proved history or its descriptors are not what a read needs. -/
  | incomplete
  /-- A coin of the wallet is locked, and Core leaves it out of the listing until it is unlocked. -/
  | locked

/-- `WTC-8`, and `WTC-7`'s last proved block, which must still be active. -/
private def standing (c : Client) (h : Handle) (proved : Backend.Anchor) : Call Standing := do
  checkInfo c h
  let (vault, markers) ← contents c h
  if markers.isEmpty || vault.isNone then return .incomplete
  unless ← anchored c markers do return .unseated
  return if ← active c proved then .usable else .incomplete

private def withChecksum (c : Client) (desc : String) : Call String := do
  let info ← call c "getdescriptorinfo" (quoted desc)
  return desc ++ "#" ++ (← liftExcept (field info "checksum" >>= str))

/-- Registers one descriptor from now on. Its caller then reads the wallet for the result. -/
private def Worker.register (w : Worker) (desc label : String) : Call Unit := do
  let reply ← w.long (.register w.handle.name (← withChecksum w.client desc) label)
  let rows ← liftExcept (array reply)
  unless rows.length == 1 && (← liftExcept (rows.mapM (field · "success" >>= bool))).all id do throw .malformed

/-- The vault script's address, as Core writes it. -/
private def Worker.address (w : Worker) : Call String := do
  let row ← call w.client "deriveaddresses" (quoted (← withChecksum w.client (descriptor w.handle.script)))
  let [address] ← liftExcept (array row) | throw .malformed
  liftExcept (str address)

private def Worker.recorded (w : Worker) : Call (Option Plan) := do
  let info ← call w.client "getaddressinfo" (quoted (← w.address)) w.handle.name
  let labels ← liftExcept (field info "labels" >>= array >>= (·.mapM str))
  return labels.findSome? (Plan.read w.handle.owner)

private def Worker.record (w : Worker) (plan : Plan) : Call Unit := do
  discard <| call w.client "setlabel" s!"{quoted (← w.address)},{quoted (plan.text w.handle.owner)}" w.handle.name

/-- `WTC-7`: the scan and a walk of the blocks above the settled block that ends at the scan's
    own block give the birthday, the lowest height among the settled block and the blocks that
    made every output the scan found live or the walk found spent. `none` when the scan's block
    is not active. -/
private def Worker.planFrom (w : Worker) (seed : Inventory) : Call (Option Plan) := do
  let c := w.client
  let settled := seed.anchor.height - min seed.anchor.height settledDepth
  let some settledHash ← Backend.blockHash c settled | return none
  let mut birthday := seed.coins.foldl (min · ·.height) settled
  let mut last := settledHash
  for height in [settled + 1:seed.anchor.height + 1] do
    let some id ← Backend.blockHash c height | return none
    let data ← Backend.block c ⟨height, id⟩
    unless data.block.prev == last do return none
    for entry in data.entries do
      for input in entry.spends do
        if input.value.script == w.handle.script then birthday := min birthday input.height
    last := id
  return if last == seed.anchor.hash then some ⟨⟨settled, settledHash⟩, birthday, []⟩ else none

/-- What one attempt at the wallet work came to. -/
inductive Outcome where
  /-- Complete, with its history proved through this block. -/
  | ready (proved : Backend.Anchor)
  /-- It holds markers, none of them active, and no scan has been given for the repair. -/
  | unseated
  /-- No recorded plan is still active, and the scan given is absent or no longer active. -/
  | needsScan
  /-- A first build with no scan to start from. It asks for none of its own (`WTC-9`). -/
  | unseeded

/-- The plan to go on with: the recorded one while its settled block is active, else a new one from
    the scan. A new plan keeps the earliest birthday a marker carries, and keeps the checkpoints of
    the old one when they cover that birthday. -/
private def Worker.plan (w : Worker) (seed : Option Inventory) (markers : List Marker) : Call (Option Plan) := do
  let old ← w.recorded
  if let some plan := old then
    if ← active w.client plan.settled then return some plan
  let some fresh ← seed.bindM w.planFrom | return none
  let floor := markers.foldl (min · ·.birthday) fresh.birthday
  let plan := match old with
    | some old => if old.birthday ≤ floor then { old with settled := fresh.settled } else { fresh with birthday := floor }
    | none => { fresh with birthday := floor }
  w.record plan
  return some plan

/-- `WTC-7`: proves the history after the highest checkpoint that is still active, or from the
    birthday, through `tip`. A range counts only when the backend names exactly its two ends and
    the block at its end is active before and after it. -/
private def Worker.prove (w : Worker) (start : Plan) (tip : Backend.Anchor) : Call Plan := do
  let c := w.client
  let mut proved := start.proved
  while true do
    let some done := proved.head? | break
    if ← active c done then break
    proved := proved.tail
  let mut plan := { start with proved }
  let mut next := (plan.proved.head?.map (·.height + 1)).getD plan.birthday
  while next ≤ tip.height do
    if ← w.halted then throw .cancelled
    let last := min (next + rangeLimit - 1) tip.height
    let some id ← Backend.blockHash c last | throw .stale
    let reply ← w.long (.rescan w.handle.name next last)
    unless (← liftExcept (field reply "start_height" >>= nat)) == next &&
        (← liftExcept (field reply "stop_height" >>= nat)) == last do throw .stale
    let kept ← match plan.proved.head? with
      | some done => active c done
      | none => pure true
    unless kept && (← active c plan.settled) && (← active c ⟨last, id⟩) do throw .stale
    plan := plan.advance ⟨last, id⟩
    w.record plan
    next := last + 1
  return plan

/-- One attempt at the wallet work, from what the wallet holds now. The settled block is re-proved
    active before the registration and before the marker, and each write is read back from the
    wallet, so an attempt that lost a reply is finished by the next one. -/
def Worker.advance (w : Worker) (seed : Option Inventory) : Call Outcome := do
  let (c, h) := (w.client, w.handle)
  w.openWallet
  checkInfo c h
  let (_, markers) ← contents c h
  if seed.isNone && !markers.isEmpty && !(← anchored c markers) then return .unseated
  let some plan ← w.plan seed markers
    | return if seed.isNone && markers.isEmpty && (← w.recorded).isNone then .unseeded else .needsScan
  if (← contents c h).1.isNone then
    unless ← active c plan.settled do throw .stale
    w.register (descriptor h.script) (plan.text h.owner)
  let (some since, _) ← contents c h | throw .stale
  -- A block that connects during the import can spend a coin the wallet does not hold yet, and only a
  -- range over that block shows it the spend. So the last range ends at a block that is still the tip.
  let mut plan := plan
  repeat
    let tip ← Backend.tip c
    let before := plan.proved.head?
    if before == some tip then break
    plan ← w.prove plan tip
    if plan.proved.head? == before then throw .stale
  let some proved := plan.proved.head? | throw .stale
  -- Core follows a new block only when the chain's time reaches the descriptor's, less a grace.
  -- Until it does, a later attempt proves each new block here.
  let header ← call c "getblockheader" (quoted (display proved.hash))
  unless since ≤ (← liftExcept (field header "time" >>= nat)) + timeGrace do throw .stale
  unless ← markers.anyM (fun m => return m.birthday ≤ plan.birthday && (← active c m.settled)) do
    unless (← active c plan.settled) && (← active c proved) do throw .stale
    w.register (descriptor (marker h.owner plan.settled.height plan.settled.hash plan.birthday)) ""
  unless (← standing c h proved) matches .usable do throw .stale
  return .ready proved

/-- `WTC-6`: the confirmed vault outputs at `tip`, from one unspent listing (immature coinbase
    outputs included) and a since-block reconciliation that shows the wallet has processed
    `tip`, discarded unless `tip` is still the tip when it ends and the wallet stands after the
    read as it did before. A moved tip is `.stale`. -/
def read (c : Client) (h : Handle) (proved tip : Backend.Anchor) : Call (Except Standing (List Coin)) := do
  let before ← standing c h proved
  unless before matches .usable do return .error before
  let rows ← liftExcept (array (← call c "listunspent"
    "1,9999999,[],true,{\"include_immature_coinbase\":true}" h.name))
  let mut coins := []
  for row in rows do
    let script ← liftExcept (field row "scriptPubKey" >>= hex)
    unless script == h.script do continue
    let deep ← liftExcept (field row "confirmations" >>= nat)
    unless 0 < deep && deep ≤ tip.height + 1 do throw .malformed
    coins := ⟨(← liftExcept (field row "txid" >>= hash), ← liftExcept (field row "vout" >>= nat)),
      ← liftExcept (field row "amount" >>= amount), tip.height + 1 - deep⟩ :: coins
  -- Core leaves a locked coin out of that listing. Then it supplies nothing, and the walk serves.
  unless (← liftExcept (array (← call c "listlockunspent" "" h.name))).isEmpty do return .error .locked
  let since ← call c "listsinceblock" (quoted (display tip.hash)) h.name
  unless (← Backend.tip c) == tip do throw .stale
  unless (← liftExcept (field since "lastblock" >>= hash)) == tip.hash do throw .internal
  -- Core lists no coin that an unconfirmed transaction it knows spends, not even after that
  -- transaction has left the mempool, and an Escape that left it needs the coin again (`DUR-31`).
  -- Such a listing supplies nothing, and the walk serves.
  let open_ ← liftExcept (field since "transactions" >>= array >>= (·.mapM fun row => do
    return (← field row "category" >>= str) == "send" && (← field row "confirmations" >>= int) == 0))
  if open_.any id then throw .stale
  let after ← standing c h proved
  unless after matches .usable do return .error after
  unless (← Backend.tip c) == tip do throw .stale
  return .ok coins.reverse

end Node.VaultWallet
