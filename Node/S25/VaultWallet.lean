import Node.Backend
import Std.Sync.Mutex
import Verifier.SHA256

/-! The node's own watch-only descriptor wallet for the vault script (`WTC-6` to `WTC-9`).

    The wallet is created blank, watch-only, descriptor-based and not loaded on startup, under a
    name hashed from the node's identity and the vault script. Its build imports `raw(<script>)`,
    the descriptor the cold scan reads, from a birthday no later than any vault output a reorg
    above the settled block could make live, and then an inert `raw(OP_RETURN …)` completion
    marker naming that settled block. A read is one unspent listing and a since-block
    reconciliation at one tip, and it counts only while a marker's anchor is still active.
    Anything else the wallet holds, a wallet with private keys, or a failed call takes it out of
    use; the caller then reads with the cold scan. -/

namespace Node.VaultWallet

open Http BackendJson Rpc Verifier

/-- `WTC-7`'s settled depth. -/
def settledDepth : Nat := 10

/-- A failed build is tried again no sooner than this. -/
def retrySecs : Nat := 60

inductive Phase where
  | idle
  | ready (since : Nat)
  | failed (retryAt : Nat)
  deriving BEq

structure Handle where
  name : String
  owner : ByteArray
  script : ByteArray
  witness : List UInt8
  phase : Std.Mutex Phase

/-- The wallet name and marker owner: a hash of the node's wallet id, node id and script. -/
def Handle.create (walletId : ByteArray) (node : Nat) (script : ByteArray) (witness : List UInt8) :
    BaseIO Handle := do
  let digest := sha256 ("btc-policy/vault-wallet/v1".toUTF8 ++ walletId ++ le 4 node ++ script)
  let owner := digest.extract 0 16
  return ⟨"btc-policy-vault-" ++ hexEncode owner, owner, script, witness, ← Std.Mutex.new .idle⟩

def descriptor (script : ByteArray) : String := s!"raw({hexEncode script})"

private def markerTag : ByteArray := "BPVW".toUTF8

/-- The settled block and birthday an import covered, as one inert output script. -/
def marker (owner : ByteArray) (height hash birthday : Nat) : ByteArray :=
  let payload := markerTag ++ owner ++ le 4 height ++ le 32 hash ++ le 4 birthday
  ⟨#[0x6a, payload.size.toUInt8]⟩ ++ payload

structure Marker where
  height : Nat
  hash : Nat
  birthday : Nat

def readMarker (owner script : ByteArray) : Option Marker := do
  guard (script.size == 62 && script.data[0]? == some 0x6a && script.data[1]? == some 60)
  guard (script.extract 2 6 == markerTag && script.extract 6 22 == owner)
  return ⟨fromLE (script.extract 22 26), fromLE (script.extract 26 58), fromLE (script.extract 58 62)⟩

/-- The script of a `raw(<hex>)` descriptor, its checksum dropped. -/
def rawScript (desc : String) : Option ByteArray := do
  let body := desc.toList.takeWhile (· != '#')
  guard (body.take 4 == "raw(".toList && body.getLast? == some ')')
  hexDecode (String.ofList (body.drop 4).dropLast)

private def quoted (text : String) : String := "\"" ++ text ++ "\""

/-- `WTC-7`: creates the wallet, or loads the one this node made before. -/
private def openWallet (c : Client) (h : Handle) : Call Unit := do
  try Backend.createWallet c h.name
  catch
    | .rpc (-4) =>
      try discard <| call c "loadwallet" s!"{quoted h.name},false" "" true
      catch
        | .rpc (-35) => pure ()
        | e => throw e
    | e => throw e

/-- `WTC-8`: a wallet with private keys enabled is refused. -/
private def checkInfo (c : Client) (h : Handle) : Call Unit := do
  let info ← call c "getwalletinfo" "" h.name
  unless !(← liftExcept (field info "private_keys_enabled" >>= bool)) &&
      (← liftExcept (field info "descriptors" >>= bool)) do
    throw .malformed
  unless (← liftExcept (field info "scanning")) matches .bool false do throw .internal

/-- Whether the vault descriptor is in, and the markers held. Anything else is a refusal. -/
private def contents (c : Client) (h : Handle) : Call (Bool × List Marker) := do
  let reply ← call c "listdescriptors" "" h.name
  let rows ← liftExcept (field reply "descriptors" >>= array)
  let mut vault := false
  let mut markers := []
  for row in rows do
    let some script := rawScript (← liftExcept (field row "desc" >>= str)) | throw .malformed
    if script == h.script then vault := true
    else if let some m := readMarker h.owner script then markers := m :: markers
    else throw .malformed
  return (vault, markers)

private def anchored (c : Client) (markers : List Marker) : Call Bool :=
  markers.anyM fun m => return (← Backend.blockHash c m.height) == some m.hash

/-- `WTC-8`: usable when it holds the vault descriptor, markers otherwise, and at least one
    marker whose anchor is still active. -/
def usable (c : Client) (h : Handle) : Call Bool := do
  checkInfo c h
  let (vault, markers) ← contents c h
  return vault && (← anchored c markers)

private def withChecksum (c : Client) (desc : String) : Call String := do
  let info ← call c "getdescriptorinfo" (quoted desc)
  return desc ++ "#" ++ (← liftExcept (field info "checksum" >>= str))

private def importOne (c : Client) (h : Handle) (desc timestamp : String) : Call Unit := do
  let full ← withChecksum c desc
  let reply ← call c "importdescriptors" s!"[\{\"desc\":{quoted full},\"timestamp\":{timestamp}}]" h.name true
  let rows ← liftExcept (array reply)
  unless rows.length == 1 && (← liftExcept (rows.mapM (field · "success" >>= bool))).all id do throw .malformed

/-- `WTC-7`: the cold scan and a walk of the blocks above the settled block that ends at the
    scan's own block give the birthday, the lowest height among the settled block and the blocks
    that made every output the scan found live or the walk found spent. The settled block is
    re-proved active before the descriptors are imported and again before the marker is. -/
def build (c : Client) (h : Handle) : Call Unit := do
  openWallet c h
  checkInfo c h
  let (vault, markers) ← contents c h
  if vault && (← anchored c markers) then return
  let tip ← Backend.tip c
  let settled := tip.height - min tip.height settledDepth
  let some settledHash ← Backend.blockHash c settled | throw .stale
  -- Core runs one scan at a time; one already running, maybe another node's, is a retry.
  let scan ← try call c "scantxoutset" s!"\"start\",[{quoted (descriptor h.script)}]" "" true
    catch
      | .rpc (-8) => throw .stale
      | e => throw e
  unless ← liftExcept (field scan "success" >>= bool) do throw .stale
  unless (← liftExcept (field scan "bestblock" >>= hash)) == tip.hash do throw .stale
  let live ← liftExcept (field scan "unspents" >>= array >>= (·.mapM (field · "height" >>= nat)))
  let mut spent := []
  let mut last := settledHash
  for height in [settled + 1:tip.height + 1] do
    let some id ← Backend.blockHash c height | throw .stale
    let data ← Backend.block c ⟨height, id⟩
    unless data.block.prev == last do throw .stale
    for entry in data.entries do
      for input in entry.spends do
        if input.value.script == h.script then spent := input.height :: spent
    last := id
  unless last == tip.hash do throw .stale
  let birthday := (live ++ spent).foldl min settled
  -- A repair never starts later than the wallet already covers.
  let reimport := !vault || markers.all (fun m => birthday < m.birthday)
  unless (← Backend.blockHash c settled) == some settledHash do throw .stale
  if reimport then
    let some born ← Backend.blockHash c birthday | throw .stale
    let header ← call c "getblockheader" (quoted (display born))
    unless (← Backend.blockHash c settled) == some settledHash do throw .stale
    importOne c h (descriptor h.script) (toString (← liftExcept (field header "time" >>= nat)))
  unless (← Backend.blockHash c settled) == some settledHash do throw .stale
  importOne c h (descriptor (marker h.owner settled settledHash birthday)) "\"now\""

/-- `WTC-6`: the confirmed vault outputs at `tip`, from one unspent listing (immature coinbase
    outputs included) and a since-block reconciliation that shows the wallet has processed
    `tip`, discarded unless `tip` is still the tip when it ends and a marker's anchor is still
    active after the read. A moved tip is `.stale`; any other failure takes the wallet out of use. -/
def read (c : Client) (h : Handle) (tip : Backend.Anchor) : Call (List S25.InputFact) := do
  unless ← usable c h do throw .internal
  let rows ← liftExcept (array (← call c "listunspent"
    "1,9999999,[],true,{\"include_immature_coinbase\":true}" h.name))
  let mut coins := []
  for row in rows do
    let script ← liftExcept (field row "scriptPubKey" >>= hex)
    unless script == h.script do continue
    coins := (← liftExcept do
      let point : S25.Outpoint := ⟨← field row "txid" >>= hash, ← field row "vout" >>= nat⟩
      return (⟨point, ← field row "amount" >>= amount, script.data.toList, h.witness⟩ : S25.InputFact)) :: coins
  let since ← call c "listsinceblock" (quoted (display tip.hash)) h.name
  unless (← Backend.tip c) == tip do throw .stale
  unless (← liftExcept (field since "lastblock" >>= hash)) == tip.hash do throw .internal
  unless ← usable c h do throw .internal
  unless (← Backend.tip c) == tip do throw .stale
  return coins.reverse

end Node.VaultWallet
