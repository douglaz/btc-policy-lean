import Node
import Node.Enroll
import Node.Keys
import Node.S25.Operator
import Node.S25.Runtime

/-! One guardian process, from its ceremony to its serving point. The process draws a parent secret,
    derives its signing key and its channel key and enrolls its two PIN slots in locked memory, and none of them
    is ever written anywhere: a guardian that stops is gone, and its configuration starts no other
    process. Until it starts, it answers endorsement and start requests on an owner-only socket
    in its ceremony folder, and the start turns this same process into the serving node. -/

namespace Node.Guardian

open Configuration (Error)

abbrev StartupError := UInt32 × String

/-- What the guardian holds in memory for the life of the process. -/
structure Held where
  signing : Secret.Key
  channel : Secret.Key
  signingPublic : ByteArray
  channelPublic : ByteArray
  pinSlots : Configuration.PinSlots
  allowDurable : Bool
  /-- Whether the ceremony had a test override, that one or the weak PIN digest cost (`MAN-38`). -/
  overridden : Bool
  /-- The backend's timing. Only a test names another. -/
  limits : Rpc.Limits
  /-- The last template that this guardian endorsed (`MAN-30`). It names no secret. -/
  endorsed : Option Toml.Document := none

/-- A request on the ceremony socket. `pilot` is the mainnet pilot setting the operator typed
    with it. A start names the sealed configuration by its absolute path, so no configuration
    secret crosses the socket. -/
inductive Request where
  | endorse (pilot : Bool) (template : ByteArray)
  | start (pilot : Bool) (path : String)

def Request.encode : Request → ByteArray
  | .endorse pilot template => ⟨#[101, if pilot then 1 else 0]⟩ ++ template
  | .start pilot path => ⟨#[115, if pilot then 1 else 0]⟩ ++ path.toUTF8

def Request.decode (bytes : ByteArray) : Option Request := do
  let pilot ← match Secret.byteAt bytes 1 with
    | 0 => some false
    | 1 => some true
    | _ => none
  let body := bytes.extract 2 bytes.size
  guard (bytes.size > 2)
  match Secret.byteAt bytes 0 with
  | 101 => return .endorse pilot body
  | 115 =>
    -- An absolute path with no NUL byte, which would cut the name the C side opens.
    guard (Secret.byteAt bytes 2 == 47 && !Secret.anyByte body (· == 0))
    let path ← String.fromUTF8? body
    return .start pilot path
  | _ => none

/-- A reply is its status on one line, then its text. -/
def replyBytes (status : UInt32) (text : String) : ByteArray := s!"{status}\n{text}".toUTF8

structure Ready where
  lifecycle : Lifecycle.Loaded
  config : Configuration.Loaded
  prepared : Configuration.Prepared
  s25 : S25.Config
  witness : ByteArray
  tls : Option Http.Tls

private def checked (result : Except Error α) : ExceptT StartupError IO α :=
  liftExcept (result.mapError Error.diagnostic)

/-- Under the routable form, and for an escape operator off this machine, the node holds a
    TLS key in a certificate bound to its sealed channel key. -/
private def tlsIdentity (config : Configuration.Loaded) (prepared : Configuration.Prepared)
    (channel : Secret.Key) : ExceptT StartupError IO (Option Http.Tls) := do
  unless prepared.routable || config.escapeOperator.any (·.tlsKey.isSome) do return none
  let manifest := (Verifier.hexDecode prepared.channel.expectedManifestHash).getD .empty
  let members := prepared.members.foldl (fun keys member => keys ++ member.channelKey) .empty
  let some tls ← Http.Tls.create channel manifest config.coordinator members
    | throw Error.tlsIdentity.diagnostic
  return some tls

/-- A refused or failed start closes its configuration's descriptor: the guardian keeps
    waiting, and each refusal would otherwise hold one more. -/
private def onFailure (cleanup : BaseIO Unit) (action : ExceptT StartupError IO α) :
    ExceptT StartupError IO α := do
  match ← (action.run.toBaseIO : IO _) with
  | .ok (.ok value) => return value
  | .ok (.error failure) =>
    cleanup
    throw failure
  | .error error =>
    cleanup
    throwThe IO.Error error

private def wipeCredentials (config : Configuration.Loaded) : BaseIO Unit := do
  for credential in config.readCredential do Secret.wipe credential
  for operator in config.escapeOperator do Secret.wipe operator.credential

/-- The shared revision-5 public validator runs before any local check. Revision 4 and older
    configurations are refused here, and so is any configuration that is not this guardian's:
    the key it holds was made in this process, so a copied configuration names another key. -/
def validate (held : Held) (path : String) (pilot : Bool) : ExceptT StartupError IO Ready := do
  let (file, bytes, isVolatile) ← match ← Secret.openConfigFile path held.allowDurable with
    | .ok opened => pure opened
    | .error 2 => throw Error.durableStorage.diagnostic
    | .error _ => throw Error.configRead.diagnostic
  onFailure (Secret.closeConfigFile file) do
    let (config, sealed, stated) ← try
        let (config, sealed) ← checked (Configuration.parseRevisionFive bytes held.pinSlots)
        pure (config, sealed, (Toml.parse bytes).toOption.map (·.publicForm))
      finally Secret.wipe bytes
    onFailure (wipeCredentials config) do
      unless isVolatile do IO.eprintln "WARNING: configuration filesystem is not tmpfs or ramfs"
      let prepared ← checked config.prepare
      checked (Configuration.checkPilot config.network pilot held.overridden)
      checked (← (Keys.checkReadCredential config).run)
      let lifecycle ← liftExcept ((← Lifecycle.load file).mapError Lifecycle.Error.diagnostic)
      liftExcept ((← lifecycle.checkFresh).mapError Lifecycle.Error.diagnostic)
      unless config.vault.signingKeys.contains held.signingPublic do throw Error.signingMembership.diagnostic
      unless prepared.own.signing == held.signingPublic do throw Error.ownSigning.diagnostic
      checked (config.checkChannelKey prepared held.channelPublic)
      unless held.endorsed == stated do throw Error.unendorsed.diagnostic
      let crypto := S25Config.nodeCrypto held.signing (Verifier.Encoding.bigValue held.signingPublic)
        config.vault.user
      let s25 ← checked (S25Config.fromValidated config sealed crypto)
      let some witness := Verifier.decodeTemplate sealed.template | throw Error.descriptorRecovery.diagnostic
      let tls ← tlsIdentity config prepared held.channel
      return { lifecycle, config, prepared, s25, witness, tls }

/-- The routable form serves TLS 1.3 only, at the node-local listen address, for connections
    that arrive at `pins`, with a share of its places for the members of `book`. The loopback form serves plaintext on `127.0.0.1` only. Either binds
    before the inode is claimed. -/
private def openListener (ready : Ready) (pins : List (String × String)) (book : Share.Book) :
    IO (Except Lifecycle.Error (Server.Handlers → IO Unit)) := do
  let port := ready.config.listenPort
  match ready.prepared.routable, ready.tls with
  | false, _ =>
    return (← Server.openListener ready.lifecycle ("127.0.0.1:" ++ toString port)).map Server.serveWith
  | true, some tls =>
    let listener ← Server.openTlsListener ready.lifecycle ready.prepared.listenHost port.toUInt16
    return listener.map fun listener => Server.serveTls listener tls pins book
  | true, none => throw (IO.userError "TLS identity required")

/-- Startup after the listener claims the generation: the S25 holder, ingress,
    reads and drivers, all over the node's one poison guard. -/
private def runtime (held : Held) (ready : Ready) (client : Rpc.Client)
    (backend : Configuration.ChainBackend) (tip : Backend.Anchor) (book : Share.Book) : IO (S25Runtime.Runtime × S25Runtime.Running) := do
  let shared ← S25State.start ready.s25 (← Clock.system) ready.lifecycle ready.tls book
  let identity := Envelope.Identity.ofConfig ready.config ready.prepared
  let limits := ready.prepared.channel
  let keys : Request.Keys := ⟨ready.config.coordinator, ready.config.vault.user, ready.witness⟩
  -- The peer-delivery report exists under the routable form only.
  let peers ← if identity.routable then
      some <$> Health.Peers.create ((identity.members.map (·.peer.id)).filter (· != identity.id))
    else pure none
  let service ← S25Ingress.Service.fromConfig shared ready.config ready.prepared keys client
    (fun link peer body deadline live fence =>
      S25Runtime.relaySend identity held.channel shared.clock limits peers link peer body deadline live fence
        (poisoned := return (← shared.latches).poisoned))
    (fun peer => do if let some peers := peers then peers.gaveUp peer (← shared.clock.unix))
  let port := S25Assembly.guarded shared client backend.rpcAddr backend.auth
    (S25Operator.openOperator shared ready.config.escapeOperator)
  -- The startup probe is only a writability check: `vault_wallet_serving` waits for a wallet read.
  let notice ← VaultCache.notices
  let vault ← VaultCache.create client
    (VaultWallet.Handle.create identity.wallet identity.id (Verifier.p2wsh ready.witness))
    shared.setWalletServing notice (return (← shared.latches).poisoned)
  let rt : S25Runtime.Runtime := {
    shared, service, reads := ← S25Http.create shared peers vault.report, client, port, identity
    channelKey := held.channel, limits, witness := ready.witness.data.toList
    partialWaits := ← IO.mkRef [], peers, vault, notice }
  return (rt, ← S25Runtime.start rt tip)

/-- Everything a start checks while the ceremony socket stays open, so that a refusal leaves
    the guardian waiting for a corrected start: the configuration, the chain backend, and the
    host names its pinned endpoints resolve to. -/
private def prepareStart (held : Held) (path : String) (pilot : Bool) :
    ExceptT StartupError IO (Ready × Configuration.ChainBackend × Rpc.Client × Backend.Anchor × Share.Book ×
      (Server.Handlers → IO Unit)) := do
  let ready ← validate held path pilot
  onFailure (do
    wipeCredentials ready.config
    Secret.closeConfigFile ready.lifecycle.file) do
    let some backend := ready.config.chainBackend | throw Error.backendMissing.diagnostic
    let client := Rpc.localCore backend.rpcAddr backend.auth held.limits
    match ← (Backend.startup client ready.config.network).run with
      | .error failure => throw (120, s!"backend check failed {repr failure}")
      | .ok false =>
        IO.eprintln "WARNING: wallet RPC unavailable, using slow vault scans"
      | .ok true => pure ()
    -- The watch starts here. After the claim a failed read would end the guardian for good.
    let tip ← match ← (Backend.tip client).run with
      | .error failure => throw (120, s!"backend check failed {repr failure}")
      | .ok tip => pure tip
    let pins ← if ready.prepared.routable then Http.arrivalPins ready.prepared.own.peer.endpoints
      else pure (.ok [])
    let .ok pins := pins | throw (130, "local endpoint host name does not resolve")
    let others := if ready.prepared.routable then
        ready.prepared.members.filter (·.peer.id != ready.prepared.channel.id) else []
    let book ← Share.Book.create (others.map fun member => (member.peer.id, member.peer.endpoints))
    let .ok opened ← (openListener ready pins book).toBaseIO | throw (124, "listener bind failed")
    let serve ← liftExcept (opened.mapError Lifecycle.Error.diagnostic)
    return (ready, backend, client, tip, book, serve)

/-- A fault raised during a start's checks, refused like any other step before the claim. -/
def startFault (fault : IO.Error) : StartupError := (143, s!"start failed before the generation claim: {fault}")

/-- Refuses before the socket closes: the operator sees the reason and the guardian waits. -/
private def refuse (connection : Secret.CeremonyConnection) (failure : StartupError) : IO Unit := do
  -- A closed error stream must not end the guardian: the requester still hears the refusal.
  discard <| (IO.eprintln failure.2).toBaseIO
  discard <| Secret.ceremonyReply connection (replyBytes failure.1 failure.2)

/-- Once the listener is bound and the generation claimed, remove the ceremony socket before
    serving requests on the network. The client that asked for the start hears the outcome. -/
private def start (held : Held) (listener : Secret.CeremonyListener)
    (connection : Secret.CeremonyConnection) (ready : Ready) (backend : Configuration.ChainBackend)
    (client : Rpc.Client) (tip : Backend.Anchor) (book : Share.Book) (serve : Server.Handlers → IO Unit) : IO UInt32 := do
  Secret.ceremonyClose listener
  book.lookup
  let started ← try some <$> runtime held ready client backend tip book catch _ => pure none
  let some (rt, running) := started
    | wipeCredentials ready.config
      refuse connection (121, "driver startup failed")
      return 121
  let credential := ready.config.readCredential.getD .empty
  try
    -- The generation is claimed, so a closed output stream costs these lines and nothing else.
    let told : IO Unit := do
      IO.println s!"node_id {ready.prepared.channel.id}"
      IO.println s!"signing_pubkey {Verifier.hexEncode held.signingPublic}"
      IO.println s!"channel_pubkey {Verifier.hexEncode held.channelPublic}"
      IO.println "started deadline thread, release and watch drivers"
      IO.println "serving point reached"
      (← IO.getStdout).flush
    discard told.toBaseIO
    discard <| Secret.ceremonyReply connection (replyBytes 0 "serving point reached")
    serve { rt.service.handlers rt.reads with credential }
    return (0 : UInt32)
  finally
    try running.finish finally wipeCredentials ready.config

/-- Answers requests until a start succeeds or the socket fails. -/
private partial def answer (held : Held) (listener : Secret.CeremonyListener) : IO UInt32 := do
  let some (connection, bytes) ← Secret.ceremonyAccept listener
    | Secret.ceremonyClose listener
      IO.eprintln Error.ceremonySocket.diagnostic.2
      return Error.ceremonySocket.diagnostic.1
  match Request.decode bytes with
  | none => refuse connection Error.ceremonyRequest.diagnostic
  | some (.endorse pilot template) =>
    match ← (Enroll.endorse held.signing held.signingPublic held.channelPublic template pilot
        held.overridden).run with
    | .ok (signature, template) =>
      -- The Operator compares this line with what they chose: no signature covers it.
      discard <| (IO.eprintln s!"endorsed with {template.values.line}").toBaseIO
      discard <| Secret.ceremonyReply connection (replyBytes 0 signature)
      return ← answer { held with endorsed := some template.stated } listener
    | .error error => refuse connection error.diagnostic
  | some (.start pilot path) =>
    -- `MAN-36`: a start refused at any step up to the generation claim, including a fault the
    -- steps raise rather than return, leaves this guardian waiting for a corrected start.
    match ← (prepareStart held path pilot).run.toBaseIO with
    | .error fault => refuse connection (startFault fault)
    | .ok (.error failure) => refuse connection failure
    | .ok (.ok (ready, backend, client, tip, book, serve)) =>
      return ← start held listener connection ready backend client tip book serve
  answer held listener

/-- The public bundle the coordinator assembles. It names no secret. -/
def bundle (parentPublic signingPublic channelPublic : ByteArray) : String :=
  "{\n" ++
  s!"  \"parent_pubkey\": \"{Verifier.hexEncode parentPublic}\",\n" ++
  s!"  \"signing_pubkey\": \"{Verifier.hexEncode signingPublic}\",\n" ++
  s!"  \"channel_pubkey\": \"{Verifier.hexEncode channelPublic}\"\n" ++ "}"

/-- Writes the public bundle beside the socket under a name of this process, then moves it
    over `bundle.json`, so a reader never sees half a bundle. -/
private def publish (folder : System.FilePath) (text : String) : ExceptT Error IO Unit := do
  let staged := folder / s!".bundle.{← IO.Process.getPID}.json"
  unless ← Secret.writePrivate staged.toString text.toUTF8 do throw .bundleFile
  match ← (IO.FS.rename staged (folder / "bundle.json")).toBaseIO with
  | .ok () => pure ()
  | .error _ =>
    let _ ← (IO.FS.removeFile staged).toBaseIO
    throw .bundleFile

/-- What one ceremony makes: the two keys with their public values, and the PIN slots. -/
structure Enrolled where
  signing : Secret.Key
  channel : Secret.Key
  parentPublic : ByteArray
  signingPublic : ByteArray
  channelPublic : ByteArray
  pinSlots : Configuration.PinSlots

/-- The guardian's secrets for this process: its signing key from the parent secret `draw` gives, its
    channel key, and the two PIN slots at `cost`. The parent is gone before this returns. Both PIN lines are read before either is hashed, and both are wiped on
    every path. -/
def enroll (draw : ExceptT Error IO Secret.Key) (cost : Argon2.Params) :
    ExceptT Error IO Enrolled := do
  let { parentPublic, signing } ← Keys.make draw
  let some channel ← Secret.channelKey signing | throw .channelDerivation
  let (signingPublic, channelPublic) ← Enroll.publicKeys signing
  let (normal, duress) ← Enroll.readPins
  let pinSlots ← try Enroll.slots cost normal duress
    finally
      Secret.wipe normal
      Secret.wipe duress
  return { signing, channel, parentPublic, signingPublic, channelPublic, pinSlots }

/-- `MAN-38`: the weak PIN digest cost announces itself on every ceremony it lowers. -/
def weakCostWarning : String :=
  "WARNING: weak PIN digest cost (--allow-weak-kdf or BTC_POLICY_ALLOW_WEAK_KDF=1): test guardians only"

/-- `btc-policy-node --ceremony DIR`: the socket first, so that a folder another guardian uses
    is refused before any PIN is typed; then the keys and the PIN slots; then the public bundle
    on standard output and in `DIR/bundle.json`; then requests until the start. -/
def ceremony (folder : String) (draw : ExceptT Error IO Secret.Key) (weak allowDurable : Bool)
    (limits : Rpc.Limits := {}) : IO UInt32 := do
  Secret.abortOnPanic
  let fail := fun (error : Error) => do
    IO.eprintln error.diagnostic.2
    return error.diagnostic.1
  unless ← Secret.hardenProcess do return ← fail .hardening
  let (listener, isVolatile) ← match ← Secret.ceremonyListen folder allowDurable with
    | .ok opened => pure opened
    | .error 2 => return ← fail .durableStorage
    | .error 3 => return ← fail .ceremonyFolder
    | .error _ => return ← fail .ceremonySocket
  try
    unless isVolatile do IO.eprintln "WARNING: ceremony filesystem is not tmpfs or ramfs"
    if weak then IO.eprintln weakCostWarning
    let prepared : ExceptT Error IO Held := do
      let .ok secrets ← (enroll draw (Enroll.pinCost weak)).run.toBaseIO | throw .keyLock
      let { signing, channel, parentPublic, signingPublic, channelPublic, pinSlots } ← liftExcept secrets
      let text := bundle parentPublic signingPublic channelPublic
      publish folder (text ++ "\n")
      let writeBundle : IO Unit := do
        IO.println text
        (← IO.getStdout).flush
      let .ok () ← writeBundle.toBaseIO | throw .bundleFile
      return { signing, channel, signingPublic, channelPublic, pinSlots, allowDurable,
               overridden := weak || allowDurable, limits }
    match ← prepared.run with
    | .error error => fail error
    | .ok held => try answer held listener finally Secret.wipeSlots held.pinSlots.first.store
  finally Secret.ceremonyClose listener

/-- `--endorse DIR FILE` and `--start DIR FILE`: one request to the guardian in `DIR`, whose
    answer is printed, with its status as the exit status. -/
def call (folder : String) (request : Request) : IO UInt32 := do
  let fail := fun (error : Error) => do
    IO.eprintln error.diagnostic.2
    return error.diagnostic.1
  let some reply ← Secret.ceremonyCall folder request.encode | fail .guardianUnreachable
  let some text := String.fromUTF8? reply | fail .guardianUnreachable
  let (head, body) := match text.splitOn "\n" with
    | head :: rest => (head, "\n".intercalate rest)
    | [] => ("", "")
  let some status := head.toNat? | fail .guardianUnreachable
  unless status < 256 do return ← fail .guardianUnreachable
  if status == 0 then IO.println body else IO.eprintln body
  return status.toUInt32

end Node.Guardian
