import Node
import Node.Enroll
import Node.SetupWire
import Node.S25.Operator
import Node.S25.Runtime

namespace Node.Guardian

open Configuration (Error)
open Verifier
open Lean (Json toJson)

structure Host where
  endpoints : List String
  backend : String
  listenAddr : Option String := none
  pilot : Bool := false
  weak : Bool := false
  escape : Bool := false

def Host.parse : List String → Host → Option Host
  | [], host => if host.endpoints.isEmpty || host.backend.isEmpty then none else some host
  | "--endpoint" :: addr :: rest, host => Host.parse rest { host with endpoints := host.endpoints ++ [addr] }
  | "--backend" :: addr :: rest, host =>
    if host.backend.isEmpty then Host.parse rest { host with backend := addr } else none
  | "--listen-addr" :: addr :: rest, host =>
    if host.listenAddr.isNone then Host.parse rest { host with listenAddr := some addr } else none
  | "--escape-credential" :: rest, host => if host.escape then none else Host.parse rest { host with escape := true }
  | "--pilot-mainnet" :: rest, host => if host.pilot then none else Host.parse rest { host with pilot := true }
  | "--allow-weak-kdf" :: rest, host => if host.weak then none else Host.parse rest { host with weak := true }
  | _, _ => none

structure Held where
  signing : Secret.Key
  channel : Secret.Key
  parentPublic : ByteArray
  signingPublic : ByteArray
  channelPublic : ByteArray
  host : Host
  port : Nat
  auth : Secret.Locked
  escape : Option Secret.Locked
  client : Rpc.Client
  tlsKey : ByteArray
  pairSecret : Secret.Locked

structure Endorsed where
  configuration : Configuration.Public
  digest : ByteArray
  id : Nat

structure Ready where
  attempt : ByteArray
  config : Configuration.Loaded
  prepared : Configuration.Prepared
  s25 : S25.Config
  witness : ByteArray
  tls : Option Http.Tls
  tip : Backend.Anchor
  book : Share.Book

private def Ready.wipe (ready : Ready) : BaseIO Unit := do
  Secret.wipeSlots ready.config.pinSlots.first.store
  for credential in ready.config.readCredential do Secret.wipe credential
  for operator in ready.config.escapeOperator do Secret.wipe operator.credential

structure State where
  paired : Option (String × ByteArray) := none
  endorsed : Option Endorsed := none
  ready : Option Ready := none
  serving : Bool := false

structure Refusal where
  word : String
  diagnostic : String

abbrev Check := ExceptT Refusal IO

private def reject (word diagnostic : String) : Check α := throw ⟨word, diagnostic⟩

private def checked (word : String) (result : Except Error α) : Check α :=
  liftExcept (result.mapError fun error => (⟨word, error.diagnostic.2⟩ : Refusal))

def checkHost (host : Host) (signingPublic channelPublic : ByteArray) (config : Configuration.Public)
    (paired : String) : Check Nat := do
  let manifest := config.manifest
  unless manifest.coordinatorAuthPubkey == paired do
    reject "coordinator-key" "configuration coordinator key differs from the pairing"
  let signing := hexEncode signingPublic
  let [own] := manifest.nodes.toList.filter (·.signingPubkey == signing)
    | reject "member" "configuration does not name this guardian's signing key exactly once"
  unless own.channelPubkey == hexEncode channelPublic && own.endpoints.toList == host.endpoints do
    reject "member" "configuration differs from this guardian's channel key or endpoints"
  checked "network" (Configuration.checkPilot config.network host.pilot host.weak)
  unless config.localValues.escapeOperator.isSome == host.escape do
    reject "escape-credential" "escape operator table and host credential must both be present or both absent"
  return own.nodeId.toNat

private def tell (line : String) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn line
  stdout.flush

private def days (lock : Nat) : String :=
  let hundredths := (lock - 0x400000) * 512 * 100 / 86400
  let fraction := hundredths % 100
  s!"{hundredths / 100}.{if fraction < 10 then "0" else ""}{fraction} days"

private def showEndorsement (held : Held) (endorsed : Endorsed) (template : VaultTemplate)
    (raw walletId : ByteArray) : IO Unit := do
  let configuration := endorsed.configuration
  let manifest := configuration.manifest
  let text := (String.fromUTF8? raw).getD ""
  tell (s!"Endorsed as node {endorsed.id} at {", ".intercalate held.host.endpoints}\n" ++
    s!"wallet_id {hexEncode walletId}\nBitcoin Core {held.host.backend}\nUser key {template.userKey}\n" ++
    s!"Recovery keys {", ".intercalate template.recoveryKeys}\nRecovery timelock {days manifest.recoveryTimelock.toNat}\n" ++
    s!"Hot limit {manifest.hotMaxPerTx} satoshis per transaction and {manifest.hotMaxPerWindow} satoshis per " ++
    s!"{manifest.hotWindowSecs} seconds\nRefresh rate at most {manifest.refreshMaxFeerate} satoshis per virtual byte\n" ++
    s!"Escape rate at least {manifest.escapeFeerateFloor} satoshis per virtual byte\n" ++
    text ++ s!"Timing in seconds and PIN attempt budget\n{configuration.values.line}\n" ++
    s!"Check code {SetupWire.checkCode endorsed.digest}")

private def endorse (held : Held) (paired : String) (raw : ByteArray) : Check (Endorsed × String) := do
  let (configuration, assembly) ← checked "configuration" (Configuration.parseUnsigned raw)
  let id ← checkHost held.host held.signingPublic held.channelPublic configuration paired
  let some own := configuration.manifest.nodes[id]? | reject "member" "configuration has no member at this id"
  let some digest := Seal.endorsement assembly.walletId assembly.manifestHash own
    | reject "configuration" "could not compute the member endorsement digest"
  let some signature ← Secret.signDigest held.signing digest
    | reject "configuration" "could not sign the endorsement"
  let endorsed := { configuration, digest := SetupWire.checkDigest raw, id }
  let .ok () ← (showEndorsement held endorsed assembly.template raw assembly.walletId).toBaseIO
    | reject "configuration" "could not display the endorsement"
  return (endorsed, hexEncode signature)

private def tlsIdentity (config : Configuration.Loaded) (prepared : Configuration.Prepared)
    (channel : Secret.Key) : Check (Option Http.Tls) := do
  unless prepared.routable || config.escapeOperator.any (·.tlsKey.isSome) do return none
  let manifest := (hexDecode prepared.channel.expectedManifestHash).getD .empty
  let members := prepared.members.foldl (fun keys member => keys ++ member.channelKey) .empty
  let some tls ← Http.Tls.create channel manifest config.coordinator members
    | reject "backend" Error.tlsIdentity.diagnostic.2
  return some tls

private def checkedBackend (held : Held) (network : Option Configuration.Network) (deadline : Nat) :
    Check Backend.Anchor := do
  let client := held.client.until deadline
  match ← (Backend.startup client network).run with
  | .error error => reject "backend" s!"Bitcoin Core {held.host.backend} refused a startup check ({repr error})"
  | .ok false =>
    if network.isNone then discard (IO.eprintln "WARNING: wallet RPC unavailable, using slow vault scans").toBaseIO
  | .ok true => pure ()
  match ← (Backend.tip client).run with
  | .ok tip => return tip
  | .error error => reject "backend" s!"Bitcoin Core {held.host.backend} did not supply its tip ({repr error})"

private def bearer (held : Held) (coordinator : ByteArray)
    (required : Bool) (credential : Option Wire.Field) (raw normal duress : ByteArray) : Check (Option ByteArray) := do
  unless credential.isSome == required do
    reject "read-credential" "read_auth and the prepare credential must both be present or both absent"
  let some field := credential | return none
  let text := field.bytes raw
  try
    let some bytes := Secret.decodeHex text 32 | reject "read-credential" "invalid read credential format"
    try
      if Secret.equalBytes bytes (coordinator.extract 1 33) ||
          Secret.equalBytes bytes normal || Secret.equalBytes bytes duress then
        reject "read-credential" Error.readAuthReuse.diagnostic.2
      if let some escape := held.escape then
        if ← escape.withBytes (α := Bool) (fun localSecret => pure (Secret.equalBytes bytes localSecret)) then
          reject "read-credential" Error.readAuthReuse.diagnostic.2
      -- Loading a key consumes an exclusive buffer. The comparison scope still owns these bytes.
      match ← Secret.loadKey (bytes.extract 0 bytes.size) with
      | .ok key =>
        if (← Secret.publicKey key) == some coordinator then reject "read-credential" Error.readAuthReuse.diagnostic.2
      | .error 1 => pure ()
      | .error _ => reject "read-credential" "could not check the read credential"
      return some (Secret.joined ["Bearer ".toUTF8, text])
    finally Secret.wipe bytes
  finally Secret.wipe text

private def checkDeadline (deadline : Nat) : Check Unit := do
  unless (← IO.monoMsNow) < deadline do reject "backend" "preparation exceeded its deadline"

private def prepare (held : Held) (paired : String) (endorsed : Option Endorsed)
    (check attempt : ByteArray) (signatures : List String) (normalField duressField : Wire.Field)
    (credential : Option Wire.Field) (body : ByteArray) (wipeBody : BaseIO Unit) : Check Ready := do
  let deadline := (← IO.monoMsNow) + 240000
  let some endorsed := endorsed | reject "check" "no configuration has been endorsed"
  unless check == endorsed.digest do reject "check" "configuration digest differs from the last endorsement"
  let nodes := endorsed.configuration.manifest.nodes
  unless nodes.size == signatures.length && signatures.all (fun signature =>
      let bytes := signature.toUTF8
      bytes.size ≤ 144 && (Secret.decodeHex bytes (bytes.size / 2)).isSome) do
    reject "endorsement" "incorrect number or format of endorsements"
  unless 1 ≤ normalField.width && normalField.width ≤ 63 &&
      1 ≤ duressField.width && duressField.width ≤ 63 do
    reject "pins" "PIN lengths must be 1 to 63 bytes"
  let some normal ← normalField.locked body | reject "backend" "could not lock the Normal PIN"
  let some duress ← duressField.locked body
    | normal.wipe; reject "backend" "could not lock the Duress PIN"
  let cleanup ← IO.mkRef (none : Option ByteArray)
  let escape ← IO.mkRef (none : Option ByteArray)
  let slotsHeld ← IO.mkRef (none : Option Configuration.PinSlots)
  let done ← IO.mkRef false
  try
    let hash (normal duress : ByteArray) : Check _ := do
      unless SetupWire.pinValid normal && SetupWire.pinValid duress && !Secret.equalBytes normal duress do
        reject "pins" "PINs must be distinct strings of 1 to 63 bytes"
      let coordinator := (hexDecode paired).getD .empty
      cleanup.set (← bearer held coordinator endorsed.configuration.localValues.readAuth credential body normal duress)
      wipeBody
      checkDeadline deadline
      let nodes := (nodes.toList.zip signatures).toArray.map fun (node, signature) =>
        { node with channelEndorsement := signature }
      let manifest := { endorsed.configuration.manifest with nodes }
      let text := Configuration.render manifest endorsed.configuration.localValues
      let (checkedConfig, sealed) ← checked "endorsement" (Configuration.parseEndorsed text.toUTF8)
      let id ← checkHost held.host held.signingPublic held.channelPublic checkedConfig paired
      checkDeadline deadline
      let tip ← checkedBackend held (some checkedConfig.network) deadline
      checkDeadline deadline
      let result ← (Enroll.slots (Enroll.pinCost held.host.weak) normal duress).run
      let slots ← checked (if result matches .error .equalSalts then "pins" else "backend") result
      slotsHeld.set (some slots)
      pure (checkedConfig, sealed, id, tip, slots)
    let (checkedConfig, sealed, id, tip, slots) ← try
      ExceptT.mk (normal.withView fun first => duress.withView fun second => (hash first second).run)
    finally
      normal.wipe; duress.wipe
    checkDeadline deadline
    let readCredential ← cleanup.get
    for token in readCredential do
      let reused ← Secret.withBytes (α := Bool) (token.extract 7 token.size) fun hex => do
        let some bytes := Secret.decodeHex hex 32 | return true
        Secret.withBytes (α := Bool) bytes fun bytes => liftM (Secret.slotsHold slots.first.store bytes)
      if reused then reject "read-credential" Error.readAuthReuse.diagnostic.2
    let config ← checked "configuration" (checkedConfig.load id held.port slots)
    let escapeCredential ← held.escape.mapM (fun secret => liftM secret.forExchange)
    escape.set escapeCredential
    let config := { config with
      readCredential, listenAddr := held.host.listenAddr
      escapeOperator := config.escapeOperator.map (fun operator => { operator with credential := escapeCredential.getD .empty }) }
    let prepared ← checked "configuration" config.prepare
    let crypto := S25Config.nodeCrypto held.signing (Encoding.bigValue held.signingPublic) config.vault.user
    let s25 ← checked "configuration" (S25Config.fromValidated config sealed crypto)
    let some witness := decodeTemplate sealed.template | reject "configuration" "cannot make the vault witness script"
    checkDeadline deadline
    let tls ← tlsIdentity config prepared held.channel
    let others := if prepared.routable then prepared.members.filter (·.peer.id != id) else []
    let book ← Share.Book.create (others.map fun member => (member.peer.id, member.peer.endpoints))
    checkDeadline deadline
    done.set true
    return { attempt, config, prepared, s25, witness, tls, tip, book }
  finally
    unless ← done.get do
      for slots in ← slotsHeld.get do Secret.wipeSlots slots.first.store
      for bytes in ← cleanup.get do Secret.wipe bytes
      for bytes in ← escape.get do Secret.wipe bytes

private def object (name value : String) : Routes.Reply :=
  .json 200 (.mkObj [(name, .str value)])

private def bundle (held : Held) : Routes.Reply :=
  .json 200 (.mkObj [("parent_pubkey", .str (hexEncode held.parentPublic)),
    ("signing_pubkey", .str (hexEncode held.signingPublic)), ("channel_pubkey", .str (hexEncode held.channelPublic))])

/-- The one worker permit precedes all state changes. A refusal at step 8 of WIR-46
    clears the earlier endorsement or preparation as specified. -/
private def apply (held : Held) (state : IO.Ref State) (presented body : ByteArray)
    (request : SetupWire.Request) (wipeBody : BaseIO Unit) : Check Routes.Reply := do
  let current ← state.get
  if current.serving then return .dropped
  match request with
  | .pair version coordinator _ =>
    unless version == Encoding.wireRevision do reject "protocol-version" s!"unsupported setup protocol revision {version}"
    let some key := DescriptorGrammar.compressedPoint coordinator
      | reject "certificate" "pairing coordinator is not a compressed secp256k1 public key"
    unless SetupWire.binds held.tlsKey presented key do
      reject "certificate" "caller certificate does not bind to the offered coordinator key"
    if let some (paired, _) := current.paired then
      unless paired == coordinator do reject "paired" "the guardian is already paired with another coordinator"
    else
      state.set { current with paired := some (coordinator, key) }
    return bundle held
  | .endorse configuration =>
    for ready in current.ready do ready.wipe
    state.set { current with endorsed := none, ready := none }
    let some (paired, _) := current.paired | return .dropped
    unless configuration.width ≤ Configuration.maxBytes do
      reject "configuration" Error.oversized.diagnostic.2
    let raw := configuration.bytes body
    let (endorsed, signature) ← try endorse held paired raw finally Secret.wipe raw
    state.set { current with endorsed := some endorsed, ready := none }
    return object "endorsement" signature
  | .prepare check attempt signatures normal duress credential =>
    for ready in current.ready do ready.wipe
    state.set { current with ready := none }
    let some (paired, _) := current.paired | return .dropped
    let ready ← prepare held paired current.endorsed check attempt signatures normal duress credential body wipeBody
    state.set { current with ready := some ready }
    return object "ready" (hexEncode attempt)
  | .start attempt =>
    unless current.ready.any (·.attempt == attempt) do
      reject "attempt" "the guardian did not prepare for the requested attempt"
    state.set { current with serving := true, endorsed := none }
    return object "started" (hexEncode attempt)

private def rightSecret (held : Held) (body : ByteArray) (field : Wire.Field) : IO Bool :=
  Secret.withBytes (field.bytes body) fun hex => do
    let some secret := Secret.decodeHex hex 16 | return false
    Secret.withBytes secret fun secret => held.pairSecret.withBytes fun expected =>
      pure (Secret.equalBytes secret expected)

/-- Even the head can hold PIN bytes if a caller puts them before the blank line. -/
private def setupHead (link : Http.Link) : IO (Except Routes.Reply Http.Request) := do
  let malformed : Except Routes.Reply Http.Request := .error (.error 400 "malformed")
  let some head ← Secret.Locked.allocate Server.requestHeaderLimit.toUInt32 | return malformed
  try
    match ← link.fillLocked head (head := true) with
    | 1 => head.withView fun bytes =>
      return (Http.request bytes SetupWire.Route.endorse.bound (setup := true)).elim malformed .ok
    | 2 => return malformed
    | _ => return .error (.error 408 "timeout")
  finally head.wipe

private def setupRequest (held : Held) (state : IO.Ref State) (busy : Std.Mutex Bool)
    (link : Http.Link) (bodyMillis : UInt64) : IO Routes.Reply := do
  let socket := Server.Stream.tls link
  match ← setupHead link with
  | .error reply => return reply
  | .ok request =>
    unless request.http11 do return .error 400 "malformed"
    let some route := SetupWire.Route.ofPath request.path | return ⟨404, .empty⟩
    unless request.method == "POST" do return ⟨405, .empty⟩
    let presented ← link.presented
    if route != .pair then
      let some (_, key) := (← state.get).paired | return .dropped
      unless SetupWire.binds held.tlsKey presented key do return .dropped
    unless request.hasLength && request.jsonType && request.validLength do return .error 400 "malformed"
    if request.length > route.bound then return .error 413 "too-large"
    unless ← link.armFromArrival bodyMillis do return .error 408 "timeout"
    let dispatch (body : ByteArray) (wipeBody : BaseIO Unit) : IO Routes.Reply := do
      if ← link.deadlinePassed then return .error 408 "timeout"
      let some message ← SetupWire.decode route body | return .error 400 "malformed"
      if let .pair _ _ secret := message then
        unless ← rightSecret held body secret do return .dropped
      let acquired ← busy.atomically do
        if ← get then return false
        set true
        return true
      unless acquired do return .error 503 "busy"
      try
        discard (link.arm 240000)
        match ← (apply held state presented body message wipeBody).run.toBaseIO with
        | .ok (.ok reply) => return reply
        | .ok (.error error) =>
          discard (IO.eprintln error.diagnostic).toBaseIO
          return .error 422 error.word
        | .error _ =>
          discard (IO.eprintln "guardian setup check failed during I/O").toBaseIO
          return .error 422 (match route with
            | .pair => "certificate"
            | .endorse => "configuration"
            | .prepare => "backend"
            | .start => "attempt")
      finally busy.atomically (set false)
    if route == .prepare then
      let some body ← Secret.Locked.allocate request.length.toUInt32 | return .error 422 "backend"
      try
        match ← link.fillLocked body with
        | 1 => body.withView (fun bytes => dispatch bytes body.wipe)
        | 2 => return .error 400 "malformed"
        | _ => if ← link.deadlinePassed then return .error 408 "timeout" else return .error 400 "malformed"
      finally body.wipe
    else
      let body ← try Server.readBody socket ⟨request, .empty, 0⟩ request.length.toUSize
        catch _ => return .error 400 "malformed"
      let some body := body |
        if ← link.deadlinePassed then return .error 408 "timeout" else return .error 400 "malformed"
      try dispatch body (Secret.wipe body) finally Secret.wipe body

private def setup (held : Held) (listener : Http.Listener) (tls : Http.Tls)
    (pins : List (String × String)) (bodyMillis : UInt64) : IO Ready := do
  let state ← IO.mkRef ({} : State)
  let busy ← Std.Mutex.new false
  let accept : IO Http.Link := do
    let some link ← listener.accept | throw (IO.userError "accept failed")
    return link
  try
    Server.serveEach accept (reject := Http.Link.close) (pending := listener.pending 50)
      (finished := return (← state.get).serving) fun link => do
      try
        if (← link.arrivedAt).any (fun addr => pins.any (·.1 == addr)) then
          if (← link.admit tls) != 0 then
            let reply ← setupRequest held state busy link bodyMillis
            Server.sendReply (.tls link) reply
      finally link.close
  catch error =>
    for ready in (← state.get).ready do ready.wipe
    throw error
  held.pairSecret.wipe
  let some ready := (← state.get).ready | throw (IO.userError "setup ended before a start")
  return ready

private def runtime (held : Held) (ready : Ready) : IO (S25Runtime.Runtime × S25Runtime.Running) := do
  let book := ready.book
  let shared ← S25State.create ready.s25 (← Clock.system) (pure true)
    (generationClaimed := true) (tls := ready.tls) (book := book)
  let identity := Envelope.Identity.ofConfig ready.config ready.prepared
  let limits := ready.prepared.channel
  let keys : Request.Keys := ⟨ready.config.coordinator, ready.config.vault.user, ready.witness⟩
  let peers ← if identity.routable then
      some <$> Health.Peers.create ((identity.members.map (·.peer.id)).filter (· != identity.id))
    else pure none
  let service ← S25Ingress.Service.fromConfig shared ready.config ready.prepared keys held.client
    (fun link peer body deadline live fence =>
      S25Runtime.relaySend identity held.channel shared.clock limits peers link peer body deadline live fence
        (poisoned := return (← shared.latches).poisoned))
    (fun peer => do if let some peers := peers then peers.gaveUp peer (← shared.clock.unix))
  let port := S25Assembly.guardedLocked shared held.client held.host.backend held.auth
    (S25Operator.openOperator shared ready.config.escapeOperator)
  let notice ← VaultCache.notices
  let vault ← VaultCache.create held.client
    (VaultWallet.Handle.create identity.wallet identity.id (p2wsh ready.witness))
    shared.setWalletServing notice (return (← shared.latches).poisoned)
  let rt : S25Runtime.Runtime := {
    shared, service, reads := ← S25Http.create shared peers vault.report (SetupWire.attemptHash ready.attempt),
    client := held.client, port, identity, channelKey := held.channel, limits, witness := ready.witness.data.toList
    partialWaits := ← IO.mkRef [], peers, vault, notice }
  return (rt, ← S25Runtime.start rt ready.tip)

def weakCostWarning : String := "WARNING: weak PIN digest cost (--allow-weak-kdf): test guardians only"

private def authenticate : Check Secret.Locked := do
  let some line ← Secret.readLockedLine "Bitcoin Core user:password\n" 4096
    | reject "backend" "could not read the Bitcoin Core credential"
  try
    let encoded ← line.withBytes (α := Option Secret.Locked) fun bytes => do
      let mut colon := bytes.size
      for index in [:bytes.size] do
        if Secret.byteAt bytes index == 58 then
          colon := index
          break
      unless 0 < colon && colon + 1 < bytes.size &&
          !Secret.anyByte bytes (fun byte => byte < 32 || byte == 127) do return none
      Secret.withBytes (Secret.base64 bytes) (fun encoded => liftM (Secret.lockBytes encoded))
    let some auth := encoded | reject "backend" "invalid Bitcoin Core credential"
    return auth
  finally line.wipe

private def escapeCredential : Check Secret.Locked := do
  let some line ← Secret.readLockedLine "Escape operator credential\n" 64
    | reject "escape-credential" "could not read the escape operator credential"
  try
    let locked ← line.withBytes (α := Option Secret.Locked) fun text => do
      let some bytes := Secret.decodeHex text 32 | return none
      Secret.withBytes bytes (fun bytes => liftM (Secret.lockBytes bytes))
    let some credential := locked | reject "escape-credential" Error.operatorCredential.diagnostic.2
    return credential
  finally line.wipe

def run (host : Host) (draw : ExceptT Error IO Secret.Key := Keys.generate)
    (limits : Rpc.Limits := {}) (bodyMillis : UInt64 := 30000) : IO UInt32 := do
  Secret.abortOnPanic
  unless ← Secret.hardenProcess do
    IO.eprintln Error.hardening.diagnostic.2
    return Error.hardening.diagnostic.1
  let guardian : Check Unit := do
    unless ← Secret.pairingOutput do reject "member" "pairing output requires a terminal, pipe or socket"
    let some form := SetupWire.endpointsForm host.endpoints | reject "member" "invalid guardian endpoints"
    let some endpoint := host.endpoints.head?.bind SocketAddress.parse | reject "member" "missing first endpoint"
    let some backend := SocketAddress.parse host.backend | reject "backend" Error.backendAddress.diagnostic.2
    unless backend.kind != .name do reject "backend" Error.backendAddress.diagnostic.2
    let listenHost ← checked "member" (Configuration.listenHost (form == .routable) host.endpoints endpoint.port host.listenAddr)
    let auth ← authenticate
    try
      let escape ← if host.escape then some <$> escapeCredential else pure none
      try
        let { signing, parentPublic } ← checked "member" (← (Keys.make draw).run)
        let some signingPublic ← Secret.publicKey signing | reject "member" Error.keyPublic.diagnostic.2
        let some channel ← Secret.channelKey signing | reject "member" Error.channelDerivation.diagnostic.2
        let some channelPublic ← Secret.publicKey channel | reject "member" Error.keyPublic.diagnostic.2
        let some seed ← Secret.randomBytes 32 | reject "certificate" "could not draw a TLS key"
        let identity ← Secret.withBytes (α := Option Http.Tls × Option ByteArray) seed fun seed => do
          let tls ← Http.Tls.unbound seed (Secret.buffer 32) (Secret.buffer 33) .empty
          return (tls, ← Http.Tls.seedPublic seed)
        let (some tls, some tlsKey) := identity | reject "certificate" "could not make a TLS identity"
        let some rawSecret ← Secret.randomBytes 16 | reject "member" "could not draw the pairing secret"
        let some pairSecret ← Secret.withBytes (α := Option Secret.Locked) rawSecret
          (fun bytes => liftM (Secret.lockBytes bytes)) | reject "member" "could not lock the pairing secret"
        try
          let guard ← Poison.create false false (pure true)
          let client := Rpc.guardianCore host.backend auth guard limits
          let held : Held := {
            signing, channel, parentPublic, signingPublic, channelPublic, host
            port := endpoint.port, auth, escape, client, tlsKey, pairSecret }
          let .ok pins ← Http.arrivalPins host.endpoints | reject "member" "a guardian endpoint did not resolve"
          let bindHost ← if host.listenAddr.isSome then pure listenHost else do
            let some (literal, _) := pins.head? | reject "member" "no guardian address resolved"
            let some address := SocketAddress.parse literal | reject "member" "invalid resolved address"
            pure address.host
          if host.weak then IO.eprintln weakCostWarning
          unless backend.host == "127.0.0.1" || backend.host == "::1" do
            IO.eprintln "WARNING: Bitcoin Core credentials travel in plaintext. Keep this network private or encrypt it."
          discard <| checkedBackend held none ((← IO.monoMsNow) + 240000)
          let some listener ← Http.Listener.bind bindHost endpoint.port.toUInt16 128
            | reject "member" "guardian listener bind failed"
          SetupWire.makeCode (α := Unit) host.endpoints tlsKey pairSecret fun code => do
            let stdout ← IO.getStdout
            stdout.write code
            stdout.putStrLn ""
            stdout.flush
          let ready ← setup held listener tls pins bodyMillis
          try
            ready.book.lookup
            let (rt, running) ← runtime held ready
            try
              discard (tell s!"node_id {ready.prepared.channel.id}\nserving point reached").toBaseIO
              let handlers := { rt.service.handlers rt.reads with credential := ready.config.readCredential.getD .empty }
              if ready.prepared.routable then
                let some tls := ready.tls | reject "certificate" "serving TLS identity missing"
                Server.serveTls listener tls pins ready.book handlers
              else Server.serveNativePlain listener handlers
            finally running.finish
          finally ready.wipe
        finally pairSecret.wipe
      finally for credential in escape do credential.wipe
    finally auth.wipe
  match ← guardian.run.toBaseIO with
  | .ok (.ok ()) => return 0
  | .ok (.error error) =>
    IO.eprintln error.diagnostic
    return 1
  | .error _ =>
    IO.eprintln "guardian stopped after an I/O failure"
    return 1

end Node.Guardian
