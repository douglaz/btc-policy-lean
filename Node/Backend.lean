import Node.Rpc
import Node.Config
import Verifier.Transaction

namespace Node.Backend

open Http BackendJson Rpc Verifier

structure Anchor where
  height : Nat
  hash : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

structure Block where
  height : Nat
  hash : Nat
  prev : Nat
  deriving BEq, Repr

def Block.anchor (b : Block) : Anchor := ⟨b.height, b.hash⟩

def publicChallenge := "512103ad5e0edad18cb1f0fc0d28a3d4f1f3e445640337489abb10404f2d1e086be430210359ef5021964fe22d6f8e05b2463c9540ce96883fe3b278760f048f5189f2e6c452ae"

def identity (network : Configuration.Network) (info : J) : Read Bool := do
  let name ← str (← field info "chain")
  match network, field? info "signet_challenge" with
  | .regtest, none => return name == "regtest"
  | .bitcoin, none => return name == "main"
  | .signet, some challenge => return name == "signet" && (← str challenge).toLower == publicChallenge
  | _, _ => return false

def createWallet (c : Client) (name : String) : Call Unit := do
  let reply ← call c "createwallet" s!"\"{name}\",true,true,\"\",false,true,false"
  unless (← liftExcept (field reply "name" >>= str)) == name do throw .malformed

/-- Check writability by creating a blank watch-only wallet. A probe failure is advisory. -/
private def probe (c : Client) : Call Bool := do
  let some nonce ← Secret.randomBytes 16 | return false
  let name := "probe-" ++ hexEncode nonce
  try
    createWallet c name
    let _ ← call c "unloadwallet" s!"\"{name}\",false"
    return true
  catch _ => return false

def startup (c : Client) (network : Option Configuration.Network) : Call Bool := do
  let info ← call c "getblockchaininfo"
  if let some network := network then
    unless ← liftExcept (identity network info) do throw .chain
  if ← liftExcept (field info "initialblockdownload" >>= bool) then throw .downloading
  let indexes ← call c "getindexinfo" "\"txindex\""
  unless ((field indexes "txindex" >>= (field · "synced") >>= bool).toOption == some true) do throw .index
  let relay ← call c "getnetworkinfo"
  unless (← liftExcept (field relay "incrementalfee" >>= amount)) ≤ 1000 do throw .relay
  probe c

def blockHash (c : Client) (h : Nat) : Call (Option Nat) := optional (-8) do
  liftExcept (hash (← call c "getblockhash" (toString h)))

def tip (c : Client) : Call Anchor := do
  -- Core reports both fields from the same active chain state.
  let info ← call c "getblockchaininfo"
  liftExcept do
    return ⟨← field info "blocks" >>= nat, ← field info "bestblockhash" >>= hash⟩

def activeHeader (c : Client) (id : Nat) : Call (Option (Anchor × Nat)) := do
  let some header ← optional (-5) (call c "getblockheader" s!"\"{display id}\"") | return none
  unless (← liftExcept (field header "hash" >>= hash)) == id do throw .malformed
  if (← liftExcept (field header "confirmations" >>= int)) ≤ 0 then return none
  let h ← liftExcept (field header "height" >>= nat)
  unless (← blockHash c h) == some id do return none
  return some (⟨h,id⟩, ← liftExcept (field header "mediantime" >>= nat))

structure Raw where
  tx : Transaction
  id : Nat
  bytes : ByteArray
  weight : Nat
  stacks : Array (List ByteArray)

def parseRaw (bytes : ByteArray) (keepStacks := true) : Read Raw := do
  let .ok (tx, digest, base, stacks) := Transaction.parseWithWitness bytes keepStacks | throw .malformed
  return ⟨tx, fromLE digest, bytes, 3 * base + bytes.size, stacks⟩

def checked (obj : J) : Read Raw := do
  let raw ← parseRaw (← hex (← field obj "hex"))
  let claimed ← hash (← field obj "txid")
  unless raw.id == claimed do throw .malformed
  return raw

def transaction (c : Client) (id : Nat) : Call (Option (Raw × Option Nat)) := optional (-5) do
  let r ← call c "getrawtransaction" s!"\"{display id}\",true"
  let raw ← liftExcept (checked r)
  unless raw.id == id do throw .malformed
  let block ← liftExcept ((field? r "blockhash").mapM hash)
  return (raw, block)

/-- Where a transaction stands, asked for by its txid alone. -/
inductive Presence where
  | absent | resident | confirmed
  deriving BEq, Repr

/-- The mempool membership of each named transaction, and for the others whether the active chain
    holds them. A confirmed one comes back whole, so a batch asks for a few. -/
def presence (c : Client) (ids : List Nat) : Call (List Presence) := do
  let ask := fun (ids : List Nat) (method rest : String) => do
    if ids.isEmpty then return []
    let rows ← batch c (ids.map fun id => ⟨method, s!"\"{display id}\"{rest}"⟩)
    rows.mapM fun row => optional (-5) (liftExcept row)
  let resident := (ids.zip (← ask ids "getmempoolentry" "")).filterMap fun (id, row) => row.map fun _ => id
  let mut rest := ids.filter (!resident.contains ·)
  let mut confirmed := []
  while !rest.isEmpty do
    let (chunk, tail) := rest.splitAt 8
    rest := tail
    for id in chunk, row in ← ask chunk "getrawtransaction" ",true" do
      let some row := row | continue
      unless (← liftExcept (field row "txid" >>= hash)) == id do throw .malformed
      -- Core counts confirmations on the active chain alone.
      if 0 < (← liftExcept ((field? row "confirmations").elim (pure 0) nat)) then confirmed := id :: confirmed
  return ids.map fun id =>
    if resident.contains id then .resident else if confirmed.contains id then .confirmed else .absent

abbrev Point := Nat × Nat
def point (i : TxInput) : Point := (fromLE i.txid, i.vout)
def pointParams (p : Point) := s!"\"{display p.1}\",{p.2}"

/-- An unspent output and its confirmations, 0 for one that only the mempool holds. -/
structure Output where
  value : TxOutput
  depth : Nat
  deriving BEq

def Output.confirmed (o : Output) : Bool := 0 < o.depth

def output (o : J) : Read TxOutput := do
  return ⟨← amount (← field o "value"), ← hex (← field (← field o "scriptPubKey") "hex")⟩

/-- Each named output while it is unspent, in the mempool's view or, without it, on the active chain. -/
def prevouts (c : Client) (ps : List Point) (mempool := true) : Call (List (Option Output)) := do
  let mut rest := ps
  let mut found := []
  while !rest.isEmpty do
    let (chunk, tail) := rest.splitAt 256
    rest := tail
    let rows ← batch c (chunk.map fun p => ⟨"gettxout", s!"{pointParams p},{mempool}"⟩)
    found := (← liftExcept <| rows.mapM fun row => do
      let r ← row
      if let .null := r then return none
      return some ⟨← output r, ← nat (← field r "confirmations")⟩) :: found
  return found.reverse.flatten

def spenders (c : Client) (ps : List Point) : Call (List (Option Nat)) := do
  let items := ps.map fun (id,n) =>
    "{\"txid\":\"" ++ display id ++ "\",\"vout\":" ++ toString n ++ "}"
  let rows ← liftExcept (array (← call c "gettxspendingprevout" ("[" ++ String.intercalate "," items ++ "]")))
  unless rows.length == ps.length do throw .malformed
  liftExcept <| (rows.zip ps).mapM fun (r,p) => do
    unless ((← hash (← field r "txid")), (← nat (← field r "vout"))) == p do throw .malformed
    (field? r "spendingtxid").mapM hash

structure Spent where
  prev : Point
  value : TxOutput
  height : Nat
  witness : List ByteArray

structure Entry where
  raw : Raw
  spends : List Spent
  fee : Nat

structure Data where
  block : Block
  entries : List Entry

private def entry (coinbase : Bool) (r : J) : Read Entry := do
  let raw ← checked r
  let inputs ← array (← field r "vin")
  unless inputs.length == raw.tx.inputs.size do throw .malformed
  if coinbase then
    unless raw.tx.inputs.toList.map point == [(0, 4294967295)] do throw .malformed
    return ⟨raw, [], 0⟩
  let mut spends : List Spent := []
  for i in raw.tx.inputs, witness in raw.stacks, input in inputs do
    let p := point i
    unless p == ((← hash (← field input "txid")), (← nat (← field input "vout"))) do throw .malformed
    let prev ← field input "prevout"
    spends := (⟨p, ← output prev, ← nat (← field prev "height"), witness⟩ : Spent) :: spends
  let incoming : Nat := spends.foldl (fun n s => n + s.value.amount) 0
  let outgoing : Nat := raw.tx.outputs.foldl (fun n o => n + o.amount) 0
  unless incoming ≥ outgoing do throw .malformed
  return ⟨raw, spends.reverse, incoming - outgoing⟩

def merkle (ids : List Nat) : Read Nat := do
  let mut layer := ids.map (le 32)
  while layer.length > 1 do
    let mut parents := []
    let mut rest := layer
    repeat
      let a :: tail := rest | break
      parents := doubleSha256 (a ++ tail.headD a) :: parents
      rest := tail.drop 1
    layer := parents.reverse
  return fromLE (← need layer.head?)

def readBlock (anchor : Anchor) (r : J) : Read Data := do
  unless (← hash (← field r "hash")) == anchor.hash && (← nat (← field r "height")) == anchor.height do
    throw .stale
  let prev ← if anchor.height == 0 then pure 0 else hash (← field r "previousblockhash")
  let entries ← (← array (← field r "tx")).zipIdx.mapM fun (tx,i) => entry (i == 0) tx
  let root ← merkle (entries.map (·.raw.id))
  let bits ← hex (← field r "bits")
  unless bits.size == 4 && (← hash (← field r "merkleroot")) == root do throw .malformed
  let version ← hex (← field r "versionHex")
  unless version.size == 4 do throw .malformed
  let header := ByteArray.mk version.data.reverse ++ le 32 prev ++ le 32 root ++
    le 4 (← nat (← field r "time")) ++ ByteArray.mk bits.data.reverse ++ le 4 (← nat (← field r "nonce"))
  unless fromLE (doubleSha256 header) == anchor.hash do throw .malformed
  return ⟨⟨anchor.height,anchor.hash,prev⟩,entries⟩

/-- A serialized block, checked against the hash it was asked for: its header hashes to `id` and
    its transactions give the header's merkle root. Returns the parent's hash and the transactions
    in block order. -/
def readRawBlock (id : Nat) (bytes : ByteArray) : Read (Nat × List (Nat × Transaction)) := do
  let parsed := Binary.exact (do
    let header ← Binary.take 80
    let mut txs := #[]
    for _ in [:(← Binary.compactSize)] do
      let (tx, digest) ← Transaction.next
      txs := txs.push (fromLE digest, tx)
    return (header, txs.toList)) bytes
  let .ok (header, txs) := parsed | throw .malformed
  unless fromLE (doubleSha256 header) == id && (← merkle (txs.map (·.1))) == fromLE (header.extract 36 68) do
    throw .malformed
  return (fromLE (header.extract 4 36), txs)

/-- The reply repeats the script of every spent output three times, so a small valid transaction can
    take it past any limit. The scripts and witnesses beside each transaction's own bytes are cut
    while it is read, and what is left of a valid block stays under the limit. -/
def block (c : Client) (a : Anchor) (limit := 32 * 1024 * 1024) : Call Data := do
  let r ← call c "getblock" s!"\"{display a.hash}\",3" "" limit (cut := true)
  liftExcept (readBlock a r)

def send (c : Client) (bytes : ByteArray) (fence : WriteFence) : Call Nat := do
  -- Exact framing and minimal CompactSize encodings make the input canonical.
  let raw ← liftExcept (parseRaw bytes (keepStacks := false))
  let id ← liftExcept (hash (← callTx c raw.bytes false fence))
  unless id == raw.id do throw .malformed
  return id

end Node.Backend
