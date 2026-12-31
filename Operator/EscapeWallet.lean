import Operator.Compose
import Operator.Coordinator
import Node.S25.Operator
import Node.Server

/-! The escape wallet's listener: the other end of the node's escape-operator exchange. It
    proves the shared credential, takes one exported parent per session, pays for it with a
    child from a Bitcoin Core wallet that holds the escape keys, and submits both as one
    package. -/

namespace Operator.EscapeWallet

open Verifier
open Node.BackendJson (field array str bool)
open Node.S25Operator (Transcript sameText)

/-- The wallet's two secrets, made where the wallet runs: the credential every guardian's
    `[escape_operator]` table repeats, and the seed of the TLS key the tables pin. -/
def init (out : String) : Run String := do
  attempt (IO.FS.createDir out) s!"cannot make the new folder {out}"
  let some credential ← Node.Secret.randomBytes 32 | throw "no randomness"
  let some seed ← Node.Secret.randomBytes 32 | throw "no randomness"
  let key ← try
      let some key ← Node.Http.Tls.seedPublic seed | throw "the TLS key could not be derived"
      writeSecret s!"{out}/credential.hex" credential
      writeSecret s!"{out}/tls-seed.hex" seed
      pure key
    catch reason => do
      let _ ← (IO.FS.removeDirAll out).toBaseIO
      throw reason
    finally
      Node.Secret.wipe credential
      Node.Secret.wipe seed
  return s!"tls_pubkey_hex {hexEncode key}\ncredential.hex and tls-seed.hex written to {out}: " ++
    "the credential goes to each guardian over a private channel, the seed never leaves this machine"

/-- Whether every way to spend needs a time lock. -/
private def locked : DescriptorGrammar.Script → Bool
  | .older _ | .after _ => true
  | .verify child => locked child
  | .andV left right => locked left || locked right
  | .orI left right => locked left && locked right
  | _ => false

/-- An exported parent, as its own bytes give it. -/
structure Parent where
  txid : String
  hex : String
  vsize : Nat
  weight : Nat
  /-- Index, amount and script of every output that pays the escape wallet, whichever the export names, so
      two children of one parent never confirm both. -/
  coins : List (Nat × Nat × ByteArray)

/-- A signed child of one parent. -/
structure Child where
  parent : String
  id : String
  hex : String
  fee : Nat
  weight : Nat
  /-- What the parent pays by itself, once Bitcoin Core has said it. -/
  paid : Option Nat := none

/-- The virtual size, rounded up as Bitcoin Core rounds it. -/
def Child.vsize (child : Child) : Nat := (child.weight + 3) / 4

/-- The least virtual size of a child that spends `inputs` outputs: 10 for its frame, 41 for each input without
    its witness, 31 for a P2WPKH output, the smallest that a wallet's address has. -/
def leastChildVsize (inputs : Nat) : Nat := 41 + 41 * inputs

/-- The heaviest package Bitcoin Core takes, in weight units (`MAX_PACKAGE_WEIGHT`). -/
def maxPackageWeight : Nat := 404000

structure Wallet where
  vault : Sealed
  core : Core
  name : String
  recipient : Nat
  credential : ByteArray
  /-- The least feerate of parent and child together, in sat/vB. -/
  rate : Nat
  /-- `OPR-86` step 2: the most the child may pay, in satoshis, whatever the package feerate. -/
  maxChildFee : Nat
  /-- The latest child of each parent, so a repeated export submits the same package while its child still pays
      enough. -/
  children : IO.Ref (List Child)
  /-- The address each parent's children pay, so exports that fail take no more than one from the wallet. -/
  addresses : IO.Ref (List (String × String))
  /-- Held for a whole package, so two guardians that export one parent at once get one child. -/
  packaging : Std.Mutex Unit

private def lowerHex (text : String) (size : Nat) : Bool :=
  text.length == size && text.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private def transcript (wallet : Wallet) (request : StrictJson.Value) (answer : String) : Run Transcript := do
  let walletId ← Json.str request "wallet_id"
  let recipient ← Json.num request "recipient"
  let txid ← Json.str request "txid"
  let challenge ← Json.str request "challenge"
  unless walletId == hexEncode wallet.vault.vault.walletId do throw "another vault"
  unless recipient == wallet.recipient do throw "another recipient"
  unless lowerHex txid 64 && lowerHex challenge 64 do throw "malformed session values"
  return { wallet := walletId, recipient, txid, challenge := challenge.toUTF8, answer := answer.toUTF8 }

private def mac (wallet : Wallet) (t : Transcript) (role : Node.S25Operator.Role) : Run String := do
  let bytes ← attempt (t.mac role wallet.credential) "the proof could not be computed"
  need (String.fromUTF8? bytes) "the proof could not be computed"

private def btc (sats : Nat) : String :=
  let part := toString (sats % 100000000)
  s!"{sats / 100000000}.{"".pushn '0' (8 - part.length)}{part}"

/-- `OPR-86`: the parent that an export states, held to what Bitcoin Core reads from its bytes. The caller chose
    every number of it and can have received a PIN, so no refusal here or in `child` tells one (`OPR-8`). -/
private def parent (wallet : Wallet) (txid hex : String) (vsize : Nat) (outputs : List (Nat × Nat)) : Run Parent := do
  -- The caller's text goes into Bitcoin Core's request, so it is hex and nothing else, on a
  -- repeated export of a packaged parent too.
  unless hex.length % 2 == 0 && hex.length ≤ 800000 && lowerHex hex hex.length do
    throw "the parent is not lowercase hex"
  let decoded ← wallet.core.call "decoderawtransaction" s!"\"{hex}\""
  unless (← read (field decoded "txid" >>= str) "txid") == txid do throw "the parent is not the session's transaction"
  -- The size the child pays for is Bitcoin Core's, never the caller's.
  unless (← read (field decoded "vsize" >>= Node.BackendJson.nat) "vsize") == vsize do
    throw "the stated vsize is not the parent's"
  if outputs.isEmpty then throw "the parent exports no spendable output"
  unless (outputs.map Prod.fst).Nodup do throw "the parent repeats an exported output"
  let weight ← read (field decoded "weight" >>= Node.BackendJson.nat) "weight"
  let rows ← read (field decoded "vout" >>= array) "vout"
  let .ok descriptor := DestinationScan.Descriptor.parse wallet.vault.vault.escapeDescriptor
    | throw "the sealed escape descriptor cannot be read"
  let mut descriptor := descriptor
  let mut coins := []
  for (row, index) in rows.zipIdx do
    let script ← read (field row "scriptPubKey" >>= (field · "hex") >>= Node.BackendJson.hex) "scriptPubKey"
    let .ok (isEscape, rescanned) := descriptor.matchScript wallet.vault.vault.maxDerivationIndex script
      | throw "the sealed escape descriptor cannot be derived"
    descriptor := rescanned
    if isEscape then coins := (index, ← read (field row "value" >>= Node.BackendJson.amount) "value", script) :: coins
  for (index, amount) in outputs do
    let row ← need (item? rows index) "the parent lacks an exported output"
    unless (← read (field row "value" >>= Node.BackendJson.amount) "value") == amount do
      throw "an exported output does not hold the stated amount"
    unless coins.any (·.1 == index) do throw "an exported output does not pay the sealed escape descriptor"
  return { txid, hex, vsize, weight, coins := coins.reverse }

/-- Whether this child is still in the mempool, where the next one has to replace it. -/
private def resident (wallet : Wallet) (child : Child) : Run Bool := do
  let call := Node.Rpc.optional (-5) (Node.Rpc.call wallet.core.client "getmempoolentry" s!"\"{child.id}\"" "" replyLimit)
  return (← wallet.core.lift call "Bitcoin Core getmempoolentry").isSome

/-- A child that spends every output of the parent that pays the escape wallet to an address of the wallet, one
    for each parent, at a fee that lifts parent and child together to `rate` at the signed child's own size, and
    never above `maxChildFee`. `paid` is what the parent pays by itself. A child that replaces another one also
    pays `relay`, in sat/kvB, on top of what that one pays. -/
private def child (wallet : Wallet) (parent : Parent) (paid rate relay : Nat) : Run Child := do
  let total := (parent.coins.map (·.2.1)).sum
  let childFee := Compose.childFee rate parent.vsize paid
  let allow := fun (due : Nat) => do
    unless due ≤ wallet.maxChildFee do
      throw s!"the package feerate needs a child fee above --max-child-fee {wallet.maxChildFee}"
    -- 546 sat is the highest standard dust threshold (P2PKH), so the child's output is never dust.
    unless due + 546 ≤ total do throw "the parent's outputs hold too little for the child fee"
  -- `OPR-86` step 2. What no child can go below is refused before the wallet is asked for anything.
  let least := childFee (leastChildVsize parent.coins.length)
  allow least
  let light := fun (child : Child) => do
    unless parent.weight + child.weight ≤ maxPackageWeight do
      throw s!"parent and child weigh more than the {maxPackageWeight} weight units of a package"
    return child
  let known := (← wallet.children.get).find? (·.parent == parent.txid)
  if let some known := known then
    if childFee known.vsize ≤ known.fee then return ← light known
  let replaced ← known.filterM (resident wallet)
  let needed := fun (vsize : Nat) => max (childFee vsize) (replaced.elim 0 fun old => old.fee + (relay * vsize + 999) / 1000)
  let address ← match (← wallet.addresses.get).lookup parent.txid with
    | some address => pure address
    | none =>
      let address ← read (str (← wallet.core.call "getnewaddress" "" wallet.name)) "address"
      wallet.addresses.modify ((parent.txid, address) :: ·)
      pure address
  let inputs := parent.coins.map fun (index, _) => s!"\{\"txid\":\"{parent.txid}\",\"vout\":{index}}"
  let prevouts := parent.coins.map fun (index, amount, script) =>
    s!"\{\"txid\":\"{parent.txid}\",\"vout\":{index},\"scriptPubKey\":\"{hexEncode script}\",\"amount\":{btc amount}}"
  let sign := fun (due : Nat) => show Run Child from do
    let raw ← read (str (← wallet.core.call "createrawtransaction"
      s!"[{",".intercalate inputs}],[\{\"{address}\":{btc (total - due)}}]")) "raw child"
    let signed ← wallet.core.call "signrawtransactionwithwallet" s!"\"{raw}\",[{",".intercalate prevouts}]" wallet.name
    unless (← read (field signed "complete" >>= bool) "complete") do
      throw "the Core wallet does not hold the keys of the exported outputs"
    let childHex ← read (field signed "hex" >>= str) "signed child"
    let childBytes ← need (hexDecode childHex) "the signed child is not hex"
    let child ← read (Node.Backend.parseRaw childBytes (keepStacks := false)) "signed child"
    let [payment] := child.tx.outputs.toList | throw "the signed child must have one payment"
    let id ← read (Node.BackendJson.hash (.string parent.txid)) "parent txid"
    unless child.tx.inputs.toList.map Node.Backend.point == parent.coins.map (fun (index, _) => (id, index)) &&
        payment.amount == total - due do throw "the signed child changes the planned inputs or fee"
    return { parent := parent.txid, id := Node.BackendJson.display child.id, hex := childHex, fee := due,
             weight := child.weight }
  -- Only the signed child tells its size, and a signature can be a byte longer than the last one: the child
  -- is signed again until it pays for its own size. Each round needs a child larger than all before it.
  let mut due := needed (leastChildVsize parent.coins.length)
  for _ in [0:16] do
    allow due
    let made ← sign due
    let next := needed made.vsize
    if next ≤ due then return ← light made
    due := next
  throw "each signed child was larger than the one before"

/-- Parent and child in one `submitpackage` call, with both per-transaction results checked. Returns what the
    parent pays by itself, if Bitcoin Core says it. -/
private def submit (wallet : Wallet) (parent : Parent) (child : Child) : Run (Option Nat) := do
  -- `OPR-86` step 3: `maxfeerate` bounds each transaction by itself, and the child pays for the parent too.
  -- 0 takes that bound away; `maxChildFee` is the one that holds.
  let result ← wallet.core.call "submitpackage" s!"[\"{parent.hex}\",\"{child.hex}\"],0"
  let message ← read (field result "package_msg" >>= str) "package_msg"
  let (.object results) ← read (field result "tx-results") "tx-results" | throw "unexpected tx-results"
  let accepted := results.toList.filterMap fun (_, row) =>
    if (field row "error").toOption.isSome then none else
      (field row "txid" >>= str).toOption.map fun txid =>
        (txid, (field row "fees" >>= (field · "base") >>= Node.BackendJson.amount).toOption)
  let some (_, paid) := accepted.find? (·.1 == parent.txid) | throw "Bitcoin Core did not take the parent"
  unless message == "success" && results.size == 2 && accepted.any (·.1 == child.id) do
    throw "Bitcoin Core did not take the package"
  return paid

/-- One export, from its stated values to the package in the mempool. Returns the child's txid. -/
private def package (wallet : Wallet) (request : StrictJson.Value) : Run String := do
  let outputs ← (← Json.list request "outputs").mapM fun pair => do
    let (some #[index, amount]) := Json.items pair | throw "malformed outputs"
    return (← need (Json.nat index) "malformed outputs", ← need (Json.nat amount) "malformed outputs")
  let stated ← Json.num request "fee"
  let parent ← parent wallet (← Json.str request "txid") (← Json.str request "hex") (← Json.num request "vsize") outputs
  -- `OPR-86` step 2: fees may have risen since the flags were given, so each export reads the floor.
  let (floor, relay) ← wallet.core.get "getmempoolinfo" "" fun row => do
    return (← field row "mempoolminfee" >>= Node.BackendJson.amount, ← field row "incrementalrelayfee" >>= Node.BackendJson.amount)
  let rate := max wallet.rate ((floor + 999) / 1000)
  -- A guardian can state any fee. Bitcoin Core tells the true one with its verdict on the package, and when that
  -- is lower, a second child pays for it.
  let mut paid := ((← wallet.children.get).find? (·.parent == parent.txid)).bind (·.paid)
  for _ in [0:2] do
    let made ← child wallet parent (paid.getD stated) rate relay
    paid := (← submit wallet parent made) <|> paid
    wallet.children.modify fun all => { made with paid } :: all.filter (·.parent != parent.txid)
    if Compose.childFee rate parent.vsize (paid.getD stated) made.vsize ≤ made.fee then return made.id
  throw "Bitcoin Core states another fee of the parent each time"

private def head (status : Nat) (size : Nat) : ByteArray :=
  let reason := if status == 200 then "OK" else if status == 401 then "Unauthorized" else "Service Unavailable"
  s!"HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {size}\r\n\r\n".toUTF8

private def find (bytes : ByteArray) (pattern : ByteArray) : Option Nat :=
  (List.range (bytes.size + 1 - pattern.size)).find? fun at_ => bytes.extract at_ (at_ + pattern.size) == pattern

/-- One `POST` of at most a megabyte: its path and its JSON body. -/
private def receive (link : Node.Http.Link) : Run (String × StrictJson.Value) := do
  let limit := 1048576
  let mut bytes := ByteArray.empty
  let mut split := none
  while split.isNone do
    unless bytes.size < 8192 do throw "request head too long"
    let some chunk ← link.recv 4096 | throw "connection lost"
    if chunk.isEmpty then throw "connection closed"
    bytes := bytes ++ chunk
    split := find bytes "\r\n\r\n".toUTF8
  let stop ← need split "no request head"
  let text ← need (String.fromUTF8? (bytes.extract 0 stop)) "request head is not text"
  let lines := text.splitOn "\r\n"
  let [method, path, _] := (lines.headD "").splitOn " " | throw "malformed request line"
  unless method == "POST" do throw "only POST is served"
  let lengths := (lines.drop 1).filterMap fun line =>
    match line.splitOn ":" with
    | [name, value] => if name.toLower == "content-length" then value.trimAscii.toString.toNat? else none
    | _ => none
  let [length] := lengths | throw "one Content-Length is required"
  unless length ≤ limit do throw "request body too long"
  let mut body := bytes.extract (stop + 4) bytes.size
  while body.size < length do
    let some chunk ← link.recv (min 65536 (length - body.size)).toUInt32 | throw "connection lost"
    if chunk.isEmpty then throw "connection closed"
    body := body ++ chunk
  return (path, ← Json.parse ((String.fromUTF8? body).getD "") "the request body")

private def send (link : Node.Http.Link) (status : Nat) (body : String) : Run Unit := do
  unless ← link.answer (head status body.utf8ByteSize) body.toUTF8 do throw "the reply could not be written"

/-- One connection: a session proved by this wallet, then one export proved by the node over
    the answer this wallet just issued. Nothing else is answered with a receipt. `owe` runs once the
    export is proved, before its package: from then on the guardian is owed an answer. -/
private def exchange (wallet : Wallet) (link : Node.Http.Link) (owe : BaseIO Unit) : Run String := do
  let (path, session) ← receive link
  unless path == "/session" do
    send link 401 "{}"
    throw "another request before a session"
  let some fresh ← Node.Secret.randomBytes 32 | throw "no randomness"
  let answer := hexEncode fresh
  let asked ← try transcript wallet session answer catch reason => do
    send link 401 "{}"
    throw s!"session refused: {reason}"
  send link 200 s!"\{\"answer\":\"{answer}\",\"proof\":\"{← mac wallet asked .listener}\"}"
  let _ ← link.arm 10000
  let stamp ← Coordinator.unixNow
  -- A guardian opens a session on every release pass and exports only when its decision says so. Nothing that
  -- a caller states is told before it is proved (`OPR-8`).
  let next ← try pure (some (← receive link)) catch _ => pure none
  let some (path, request) := next
    | return s!"\{\"event\":\"session\",\"at\":{stamp},\"exported\":false}"
  let proven ← try
      let repeated ← transcript wallet request answer
      let proof ← Json.str request "proof"
      pure (path == "/export" && (← Json.str request "answer") == answer &&
        repeated.txid == asked.txid && repeated.challenge == asked.challenge &&
        sameText proof.toUTF8 (← mac wallet asked .node).toUTF8)
    catch _ => pure false
  unless proven do
    send link 401 "{}"
    throw "export refused: no valid proof over this session"
  owe
  let packaged ← try pure (Except.ok (← wallet.packaging.atomically (package wallet request)))
    catch reason => pure (Except.error reason)
  match packaged with
  | .ok childId =>
    send link 200 s!"\{\"receipt\":\"{← mac wallet asked .receipt}\"}"
    return s!"\{\"event\":\"package\",\"parent\":\"{asked.txid}\",\"child\":\"{childId}\",\"at\":{stamp}}"
  | .error reason =>
    send link 503 "{}"
    throw s!"export not packaged: {reason}"

/-- What the sealed templates tell every guardian about this wallet. -/
private def provisioned (vault : Sealed) : Run (String × Nat × Option String) := do
  let bytes ← readArtifact s!"{vault.directory}/node-0.toml" "node-0.toml"
  let doc ← need (Node.Toml.parse bytes).toOption "node-0.toml does not parse"
  let table ← need doc.escapeOperator "the sealed templates provision no escape operator"
  let value : String → Option Node.Toml.Value := fun name => (table.find? (·.1 == name)).map (·.2)
  let (some (.text endpoint), some (.number recipient)) := (value "endpoint", value "recipient")
    | throw "the [escape_operator] table lacks its endpoint or recipient"
  let recipient ← need recipient.toNat? "invalid escape operator recipient"
  unless recipient < 2 ^ 32 do throw "invalid escape operator recipient"
  let key ← match value "tls_pubkey_hex" with
    | none => pure none
    | some (.text key) => pure (some key)
    | some _ => throw "invalid escape operator TLS pin"
  let form ← need (SocketAddress.form endpoint) "invalid escape operator endpoint"
  unless key.isSome == (form == .routable) do throw "a routable escape operator endpoint requires a TLS pin"
  return (endpoint, recipient, key)

private def splitEndpoint (endpoint : String) : Run (String × UInt16) := do
  let parts := endpoint.splitOn ":"
  let port ← need (parts.getLast?.bind String.toNat?) s!"{endpoint} has no port"
  unless 0 < port && port < 65536 do throw s!"{endpoint} has no usable port"
  let host := ":".intercalate parts.dropLast
  let chars := host.toList
  let bracketed := chars.head? == some '[' && chars.getLast? == some ']'
  return (if bracketed then String.ofList (chars.drop 1).dropLast else host, port.toUInt16)

/-- What the listener's handshake proved of the caller: `none` for a certificate bound to a
    channel key the manifest seals for a member, otherwise the refusal. `OPR-91` and `WIR-41`
    take only a member's node on a routable link (`ADR-0031` decision 5), so a caller with no
    certificate, an unbound one, a foreign binding or the coordinator's is refused. -/
def admission (code : UInt32) : Option String :=
  if code == 0 then some "the TLS handshake failed"
  else if code < 4 then some "the client certificate is not bound to a sealed member's channel key"
  else none

/-- Serves the endpoint the sealed set provisions: plaintext when it is loopback, otherwise
    TLS 1.3 under the key the guardians pin, to members' nodes only. Each line it prints
    records one connection. Connections are served side by side, so a caller that stalls its
    handshake or its request holds up no guardian's export. -/
def serve (vault : Sealed) (core : Core) (name credentialPath : String) (seedPath listen : Option String)
    (rate maxChildFee : Nat) (count : Option Nat) : Run String := do
  let (endpoint, recipient, pinned) ← provisioned vault
  let descriptor ← need (DescriptorGrammar.parse vault.vault.escapeDescriptor).toOption
    "the sealed escape descriptor cannot be read"
  -- The child has no lock time and no relative lock, so Bitcoin Core could never sign or take it.
  if match descriptor.output with | .bare script | .wsh script | .shWsh script => locked script | _ => false then
    throw "every way to spend the sealed escape descriptor needs a time lock, and a child cannot wait for one"
  let bindEndpoint := listen.getD endpoint
  unless pinned.isSome || (Node.Http.loopback bindEndpoint).isOk do
    throw "a plaintext escape wallet must listen on loopback"
  let (host, port) ← splitEndpoint bindEndpoint
  let credential ← readSecret credentialPath 32 "the credential"
  let tls ← match pinned with
    | none => pure none
    | some pinned =>
      let seed ← readSecret (← need seedPath "this endpoint needs --tls-seed") 32 "the TLS seed"
      let made ← try
          let some key ← Node.Http.Tls.seedPublic seed | throw "the TLS key could not be derived"
          unless hexEncode key == pinned do throw "the TLS seed is not the one the sealed templates pin"
          let members ← vault.nodes.foldlM (fun keys node => do
            return keys ++ (← hexBytes node.channelPubkey 33 "channel key")) ByteArray.empty
          let coordinator ← hexBytes vault.manifest.coordinatorAuthPubkey 33 "coordinator key"
          Node.Http.Tls.unbound seed vault.vault.manifestHash coordinator members
        finally Node.Secret.wipe seed
      pure (some (← need made "the TLS identity could not be created"))
  let some listener ← Node.Http.Listener.bind host port 16 | throw s!"cannot listen on {bindEndpoint}"
  let wallet : Wallet := { vault, core, name, recipient, credential, rate, maxChildFee,
                           children := ← IO.mkRef [], addresses := ← IO.mkRef [], packaging := ← Std.Mutex.new () }
  let _ ← core.call "getwalletinfo" "" name
  let refused := fun (reason : String) => s!"\{\"event\":\"refused\",\"reason\":{Json.quote reason}}"
  -- The connections served, and those among the open ones that are owed an answer to a proved export.
  let tally ← Std.Mutex.new (α := Nat × Nat) (0, 0)
  -- One record is written at a time. The tally is not held meanwhile, so a stalled output delays no export.
  let records ← Std.Mutex.new ()
  -- The program ends here, because the listener waits for a next connection that may never come. After
  -- `count` connections it ends once no other one is owed an answer, so each of those is answered and
  -- recorded first. When a record cannot be written it ends at once with exit 1 and waits for nothing:
  -- an export in progress loses its answer, its package may have been submitted, and its guardian
  -- exports again.
  let put := fun (line : String) => show IO Unit from do
    unless ← Coordinator.write? IO.getStdout (line ++ "\n") do
      let _ ← Coordinator.write? IO.getStderr "refused: cannot write the record\n"
      IO.Process.exit 1
  let say := fun (line : String) (serves owed : Bool) => (do
    records.atomically (put line)
    tally.atomically do
      modify fun (total, owing) => (total + serves.toNat, owing - owed.toNat)
      let (total, owing) ← get
      if owing == 0 && count.any (· ≤ total) then
        put s!"served {total} connection(s)"
        IO.Process.exit 0 : IO Unit)
  say s!"\{\"event\":\"serving\",\"endpoint\":{Json.quote bindEndpoint},\"tls\":{tls.isSome},\"recipient\":{recipient}}" false false
  let accept := do (← listener.accept).getDM (throw (IO.userError "accept failed"))
  attempt (Node.Server.serveEach accept fun link => do
    let owed ← IO.mkRef false
    let owe := do
      tally.atomically (modify fun (total, owing) => (total, owing + 1))
      owed.set true
    let (line, serves) ← try
        let _ ← link.arm 5000
        let refusal ← match tls with
          | some tls => pure (admission (← Node.Http.Link.admit tls link))
          | none => pure none
        if let some reason := refusal then pure (refused reason, false) else
        match ← (exchange wallet link owe).run.toBaseIO with
        | .ok (.ok line) => pure (line, true)
        | .ok (.error reason) => pure (refused reason, true)
        | .error error => pure (refused (toString error), true)
      finally link.close
    say line serves (← owed.get)) "the listener ended"
  return ""

end Operator.EscapeWallet
