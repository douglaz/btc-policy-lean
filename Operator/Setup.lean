import Operator.Ceremony
import Operator.Client
import Std.Sync.Mutex

namespace Operator.Setup

open Verifier Node

private abbrev Run := Operator.Run

private def emit (text : String) : Run Unit := do
  unless ← Coordinator.write? IO.getStderr (text ++ "\n") do throw "setup output could not be written"

private def publicLine (prompt : String) : Run String := do
  let some held ← Secret.readLockedLine (prompt ++ "\n") 16384 false | throw "could not read setup input"
  try
    let text ← held.withBytes (α := Option String) fun bytes => pure (String.fromUTF8? bytes)
    need text "setup input must be UTF-8"
  finally held.wipe

/-- Interactive public fields each have their own prompt. List and table values use JSON. -/
private def ask (name : String) (fallback : Option String := none) : Run String := do
  let prompt := s!"{name}" ++ (fallback.map (s!" [{·}]")).getD ""
  let entered ← publicLine prompt
  if entered.trimAscii.isEmpty then need fallback s!"missing {name}" else pure entered

private def interactive (pub : String) : Run (StrictJson.Value × List SetupWire.Code) := do
  let network ← ask "Network (regtest, signet or bitcoin)"
  let hardware ← ask "Wallet policy (true or false)" (some "false")
  let user := if hardware == "true" then "user_xpub" else "user_pubkey"
  let recovery := if hardware == "true" then "recovery_xpubs" else "recovery_pubkeys"
  let userKey ← ask user
  let recoveryKeys ← ask (recovery ++ " as a JSON array")
  let lock ← ask "Recovery timelock (raw sequence value)" (some (toString Ceremony.defaultLock))
  let escape ← ask "Escape descriptor"
  let allowlist ← ask "Hot allowlist as a JSON array"
  let optionDefaults := [("max_msg_bytes", "1048576"), ("refresh_min_interval_secs", "2592000"),
    ("refresh_max_feerate", "100"), ("escape_coverage_pct", "95"), ("escape_feerate_floor", "1"),
    ("combine_slack_secs", "180"), ("epsilon_secs", "60"), ("delivery_horizon_secs", "60"),
    ("hold_secs", "21600"), ("duress_delay_secs", "21600")]
  let policy ← (Ceremony.manifestNumbers ++ Ceremony.localNumbers).mapM fun name => do
    return (name, ← ask name (optionDefaults.lookup name))
  let budget ← ask "PIN attempt budget as a JSON object" (some "{}")
  let escapeOperator ← ask "Escape operator public values as a JSON object or null" (some "null")
  let reads ← ask "Read credentials (true or false)" (some "false")
  let count ← need (← ask "Number of guardians").toNat? "the guardian count must be a number"
  unless 3 ≤ count && count ≤ Ceremony.maxGuardians && count % 2 == 1 do throw "unsupported federation shape"
  let value ← Json.parse (Json.object [
    ("network", Json.quote network), ("wallet_policy", hardware),
    (user, Json.quote userKey), (recovery, recoveryKeys), ("recovery_timelock", lock),
    ("coordinator_auth_pubkey", Json.quote pub), ("escape_descriptor", Json.quote escape),
    ("hot_allowlist", allowlist), ("policy", Json.row policy), ("pin_attempt_budget", budget),
    ("read_auth", reads)] ) "setup input"
  let value ← if escapeOperator == "null" then pure value else do
    let .object fields := value | throw "setup input must be an object"
    pure (StrictJson.Value.object (fields.push ("escape_operator", ← Json.parse escapeOperator "escape operator")))
  let codes ← (List.range count).mapM fun index => do
    let some line ← Secret.readLockedLine s!"Paste guardian {index}'s pairing code\n" 262144
      | throw s!"could not read guardian {index}'s pairing code"
    try
      let code ← line.withBytes (α := Option SetupWire.Code) SetupWire.readCode
      need code s!"guardian {index}'s pairing code is invalid"
    finally line.wipe
  return (value, codes)

private def fileInput (path : String) : Run (StrictJson.Value × List SetupWire.Code) := do
  let limit := 1048576
  let some bytes ← Secret.readSetupInput path limit.toUInt32 | throw "could not read setup input"
  try
    unless bytes.size ≤ limit do throw "setup input is too large"
    let .ok (fields, start, stop) := Wire.stringListField bytes "guardians"
      | throw "setup input requires a guardian pairing code array"
    unless 3 ≤ fields.size && fields.size ≤ Ceremony.maxGuardians && fields.size % 2 == 1 do
      throw "unsupported federation shape"
    let publicBytes := Secret.joined [bytes.extract 0 start, "[]".toUTF8, bytes.extract stop bytes.size]
    let text ← need (String.fromUTF8? publicBytes) "setup input must be UTF-8"
    let value ← Json.parse text "setup input"
    let codes ← fields.toList.zipIdx.mapM fun (field, index) => do
      let code ← Secret.withBytes (α := Option SetupWire.Code) (field.bytes bytes) SetupWire.readCode
      need code s!"guardian {index}'s pairing code is invalid"
    return (value, codes)
  finally Secret.wipe bytes

private structure Peer where
  endpoints : List String
  tls : Http.Linker
  tlsKey : ByteArray

private def Peer.make (auth : Secret.Key) (seed : Secret.Locked)
    (profile : Http.Tls) (code : SetupWire.Code) : Run Peer := do
  let tls ← seed.withBytes (α := Option Http.Tls) fun bytes => do
    let some key ← Http.Tls.seedPublic bytes | return none
    let some proof ← Secret.signDigest auth (SetupWire.bindingDigest code.tlsKey key) | return none
    profile.withProof bytes proof
  let tls ← need tls "could not create the setup TLS certificate"
  let guard ← Node.Poison.create false false (pure true)
  return ⟨code.endpoints, guard.linker (some tls), code.tlsKey⟩

private def exchange (peer : Peer) (route : SetupWire.Route) (body : ByteArray) (deadline : Nat)
    (fence : Http.WriteFence := Http.WriteFence.allow) : IO (Option (Nat × ByteArray)) := do
  if body.size > route.bound then return none
  for endpoint in peer.endpoints do
    let now ← IO.monoMsNow
    if deadline ≤ now || (← Secret.interrupted) then break
    let some link ← Http.connectLink peer.tls endpoint (min 3000 (deadline - now)) (.key peer.tlsKey) | continue
    try
      let head := s!"POST {route.path} HTTP/1.1\r\nHost: {endpoint}\r\nContent-Type: application/json\r\n" ++
        s!"Content-Length: {body.size}\r\nConnection: close\r\n\r\n"
      let left := deadline - (← IO.monoMsNow)
      unless left > 0 && (← link.arm left.toUInt64) do continue
      let result ← (Http.roundTrip link head.toUTF8 body 4096 (fence := fence)).run
      if let .ok answer := result then return some answer
    finally link.close
  return none

private def reason (status : Nat) (bytes : ByteArray) : String := Id.run do
  let choices := match status with
    | 400 => ["malformed"]
    | 408 => ["timeout"]
    | 413 => ["too-large"]
    | 422 => ["protocol-version", "certificate", "paired", "configuration", "coordinator-key", "member", "network",
       "escape-credential", "check", "endorsement", "read-credential", "backend", "pins", "attempt"]
    | 503 => ["busy"]
    | _ => []
  let .ok #[field] := Wire.fields bytes [("error", .string 32)] | return "unrecognized reply"
  return (choices.find? (field.matches bytes ·)).getD "unrecognized reply"

private def request (index : Nat) (peer : Peer) (route : SetupWire.Route) (body : ByteArray) : Run ByteArray := do
  emit s!"Waiting for guardian {index} {route.path}"
  let deadline := (← IO.monoMsNow) + (if route == .prepare then 300000 else 60000)
  repeat
    let answer ← exchange peer route body deadline
    let some (status, bytes) := answer | throw s!"guardian {index} {route.path} gave no answer"
    if status == 200 then return bytes
    let word := reason status bytes
    Secret.wipe bytes
    unless status == 503 && word == "busy" && (← IO.monoMsNow) + 500 < deadline do
      throw s!"guardian {index} {route.path} refused ({word})"
    IO.sleep 500
  throw s!"guardian {index} {route.path} timed out"

private def pair (key : Secret.Key) (codes : List SetupWire.Code) (spec : Ceremony.Spec) :
    Run (Ceremony.Spec × List Peer) := do
  let some raw ← Secret.randomBytes 32 | throw "could not draw a TLS seed"
  let seeded ← Secret.withBytes (α := Option Secret.Locked) raw (fun bytes => liftM (Secret.lockBytes bytes))
  let seed ← need seeded "could not lock the TLS seed"
  try
    let some profile ← seed.withBytes (α := Option Http.Tls) (fun bytes => liftM (SetupWire.tlsProfile bytes))
      | throw "could not create a TLS verification profile"
    let paired ← codes.zipIdx.mapM fun (code, index) => do
      let peer ← Peer.make key seed profile code
      let body ← code.secret.withBytes (α := ByteArray) fun raw =>
        pure (Secret.frameHex
          s!"\{\"protocol_version\":{Encoding.wireRevision},\"secret\":\"".toUTF8 raw
          s!"\",\"coordinator_auth_pubkey\":\"{spec.coordinator}\"}".toUTF8)
      let bytes ← try request index peer .pair body finally Secret.wipe body
      try
        let unknown := s!"guardian {index} gave an unrecognized pairing reply"
        let .ok bundle := StrictJson.parse ((String.fromUTF8? bytes).getD "") | throw unknown
        let guardian ← try
          Ceremony.guardian (if spec.people.isEmpty then none else some spec.network) bundle code.endpoints index
        catch _ => throw unknown
        return (guardian, peer)
      finally Secret.wipe bytes
    let sorted := paired.mergeSort (fun a b => a.1.signing ≤ b.1.signing)
    return ({ spec with guardians := sorted.map (·.1) }, sorted.map (·.2))
  finally
    seed.wipe
    for code in codes do code.secret.wipe

private def signature (index : Nat) (peer : Peer) (manifest : ArtifactSchema.Manifest)
    (assembly : Assembly) (configuration : String) : Run String := do
  let requestBody := (Json.row [("configuration", Json.quote configuration)]).toUTF8
  let bytes ← request index peer .endorse requestBody
  try
    let unknown := s!"guardian {index} gave an unrecognized endorsement"
    let .ok #[field] := Wire.fields bytes [("endorsement", .string 144)] | throw unknown
    let text ← need (String.fromUTF8? (field.bytes bytes)) unknown
    let signed ← hexBytes text (text.utf8ByteSize / 2) "endorsement"
    let node ← need manifest.nodes[index]? unknown
    let pub ← hexBytes node.signingPubkey 33 "guardian signing key"
    let digest ← need (Seal.endorsement assembly.walletId assembly.manifestHash node) unknown
    let .valid ← Secret.verifySignature pub signed digest
      | throw s!"guardian {index} endorsement did not verify"
    return text
  finally Secret.wipe bytes

private def pin (label : String) : Run Secret.Locked := do
  let some first ← Secret.readLockedLine s!"{label} PIN\n" 63 | throw "could not read the PIN"
  let valid ← first.withView (α := Bool) (fun bytes => pure (SetupWire.pinValid bytes))
  unless valid do
    first.wipe
    throw "a PIN must contain 1 to 63 UTF-8 bytes"
  let some second ← Secret.readLockedLine s!"Repeat {label} PIN\n" 63
    | first.wipe; throw "could not read the repeated PIN"
  let matched ← first.equal second
  second.wipe
  unless matched do
    first.wipe
    throw "the PIN entries differ"
  return first

private def prepare (index : Nat) (peer : Peer) (check : String) (attempt : ByteArray) (signatures : List String)
    (normal duress : Secret.Locked) (bearer : Option Secret.Locked) : Run Unit := do
  let attemptText := hexEncode attempt
  let head := "{\"check\":" ++ Json.quote check ++ ",\"attempt\":" ++ Json.quote attemptText ++
    ",\"endorsements\":" ++ Json.array (signatures.map Json.quote) ++ ",\"normal_pin\":"
  let comma := ",\"duress_pin\":".toUTF8
  let credentialHead := ",\"read_credential\":\"".toUTF8
  let send : IO (Except String ByteArray) := normal.withView fun normal => duress.withView fun duress => do
    let secretSize := if bearer.isSome then credentialHead.size + 65 else 0
    let size := head.utf8ByteSize + Secret.jsonQuotedSize normal + comma.size +
      Secret.jsonQuotedSize duress + secretSize + 1
    if size > SetupWire.Route.prepare.bound then return .error "preparation request exceeds its length bound"
    let some body ← Secret.Locked.allocate size.toUInt32 | return .error "could not lock the preparation request"
    try
      let offset ← body.appendAt 0 head.toUTF8
      let offset ← body.quoteAt offset normal
      let offset ← body.appendAt offset comma
      let mut offset ← body.quoteAt offset duress
      if let some value := bearer then
        offset ← body.appendAt offset credentialHead
        let at_ := offset
        value.withView fun bytes => do
          let hex := "0123456789abcdef".toUTF8
          for i in [:bytes.size] do
            let byte := Secret.byteAt bytes i
            body.put (at_ + 2 * i).toUInt32 (Secret.byteAt hex (byte >>> 4).toNat)
            body.put (at_ + 2 * i + 1).toUInt32 (Secret.byteAt hex (byte &&& 15).toNat)
        body.put (offset + 64).toUInt32 34
        offset := offset + 65
      body.put offset.toUInt32 125
      body.withView fun bytes => (request index peer .prepare bytes).run
    finally body.wipe
  let answer ← ExceptT.mk send
  try
    let unreadable := s!"guardian {index} gave an unrecognized preparation reply"
    let .ok #[field] := Wire.fields answer [("ready", .string 64)] | throw unreadable
    unless field.matches answer attemptText do throw unreadable
  finally Secret.wipe answer

private def prepareAll (peers : List Peer) (check : String) (attempt : ByteArray) (signatures : List String)
    (bearers : List (Option Secret.Locked)) : Run Unit := do
  let normal ← pin "Normal"
  try
    let duress ← pin "Duress"
    try
      if ← normal.equal duress then throw "the Normal and Duress PINs must differ"
      for ((peer, bearer), index) in (peers.zip bearers).zipIdx do
        prepare index peer check attempt signatures normal duress bearer
    finally duress.wipe
  finally normal.wipe

private def writeBearers (path : String) (bearers : List (Option Secret.Locked)) : Run Unit := do
  let lines ← IO.mkRef ([] : List ByteArray)
  try
    for (secret, index) in bearers.zipIdx do
      let value ← need secret "missing read credential"
      let line ← value.withBytes (α := ByteArray) fun raw => pure (Secret.frameHex s!"{index} ".toUTF8 raw "\n".toUTF8)
      lines.modify (line :: ·)
    let wrote ← Secret.withBytes (α := Bool) (Secret.joined (← lines.get).reverse)
      (fun bytes => liftM (Secret.writePrivate path bytes))
    unless wrote do throw s!"could not write read credentials to {path}"
  finally
    for line in ← lines.get do Secret.wipe line

private def health (net : Net) (index : Nat) (deadline : Nat) : IO (Option String) := do
  for endpoint in net.endpoints index do
    let millis := min 3000 (deadline - (← IO.monoMsNow))
    if millis == 0 then break
    let (_, some (200, bytes)) ← net.offer index endpoint "GET" "/healthz" (millis := millis) (limit := 8192)
      | continue
    let result ← Secret.withBytes bytes fun bytes => do
      let .ok fields := Wire.replyFields bytes [("setup_attempt", .string 64), ("serving", .boolean)] | return none
      let some (.boolean true) := fields[1]?.join | return none
      let some field := fields[0]?.join | return none
      let text := field.bytes bytes
      if (Secret.decodeHex text 32).isSome then return String.fromUTF8? text else return none
    if result.isSome then return result
  return none

private inductive StartFailure where
  | otherAttempt
  | refused (word : String)
  | expired

private def startOne (net : Net) (index : Nat) (peer : Peer) (attempt : ByteArray)
    (firstContact : Nat) (started : Std.Mutex (Option Nat)) (other : IO.Ref Bool) :
    IO (Except StartFailure Unit) := do
  let attemptText := hexEncode attempt
  let expected := SetupWire.attemptHash attempt
  let body := (Json.row [("attempt", Json.quote attemptText)]).toUTF8
  let mut acknowledged := false
  while !(← Secret.interrupted) do
    let now ← IO.monoMsNow
    let deadline ← started.atomically (return (← get).getD firstContact)
    if deadline ≤ now || (← Secret.interrupted) then return .error .expired
    if !acknowledged then
      let roundDeadline := min deadline (now + 60000)
      let fence : Http.WriteFence := fun write => started.atomically do
        let current ← get
        let now ← IO.monoMsNow
        if roundDeadline ≤ now || current.any (· ≤ now) || (← Secret.interrupted) then return none
        let admitted ← write
        if admitted.isSome && current.isNone then set (some (now + 300000))
        return admitted
      if let some (status, bytes) ← exchange peer .start body roundDeadline fence then
        let result ← Secret.withBytes (α := Except StartFailure Bool) bytes fun bytes => do
          if status == 200 then
            let .ok #[field] := Wire.fields bytes [("started", .string 64)] | return .error (.refused "unrecognized reply")
            return if field.matches bytes attemptText then .ok true else .error (.refused "unrecognized reply")
          match reason status bytes with
          | "busy" => return .ok false
          | "attempt" => return .error .otherAttempt
          | word => return .error (.refused word)
        match result with
        | .ok received => acknowledged := received
        | .error failure =>
          if let .otherAttempt := failure then other.set true
          return .error failure
    if ← Secret.interrupted then return .error .expired
    let deadline ← started.atomically (return (← get).getD firstContact)
    if let some seen ← health net index deadline then
      if seen == expected then return .ok ()
      other.set true
      return .error .otherAttempt
    IO.sleep (min 250 (deadline - (← IO.monoMsNow))).toUInt32
  return .error .expired

private def startAll (net : Net) (peers : List Peer) (attempt : ByteArray)
    (started : Std.Mutex (Option Nat)) (other : IO.Ref Bool) : Run Unit := do
  for index in [:peers.length] do emit s!"Waiting for guardian {index} /setup/start and /healthz"
  let firstContact := (← IO.monoMsNow) + 60000
  let tasks ← peers.zipIdx.mapM fun (peer, index) =>
    IO.asTask (startOne net index peer attempt firstContact started other) .dedicated
  let mut failures := []
  for (task, index) in tasks.zipIdx do
    match ← IO.wait task with
    | .ok (.ok ()) => pure ()
    | .ok (.error .otherAttempt) =>
      failures := s!"guardian {index} reached by another setup attempt" :: failures
    | .ok (.error (.refused word)) =>
      failures := s!"guardian {index} /setup/start refused ({word})" :: failures
    | _ => failures := s!"guardian {index} did not serve under this attempt before the deadline" :: failures
  unless failures.isEmpty do throw ("; ".intercalate failures.reverse)

private def parentOf (path : System.FilePath) : Run System.FilePath :=
  attempt (IO.FS.realPath (path.parent.getD ".")) s!"could not resolve the parent of {path}"

private def output (out : System.FilePath) (bearers : Option String) (readAuth shared : Bool) : Run (List String) := do
  unless ← Secret.pathAbsent out.toString do throw s!"output folder {out} already exists or is inaccessible"
  let notes ← Ceremony.checkNamespace (out.parent.getD ".") shared
  unless readAuth == bearers.isSome do throw "--read-credential-out is required exactly when read_auth is true"
  if let some path := bearers then
    unless ← Secret.pathAbsent path do throw s!"read credential path {path} already exists or is inaccessible"
    let leaf := (out.toString.splitOn "/").getLast?.getD ""
    let outArea := (← parentOf out) / leaf
    let bearerArea ← parentOf path
    try discard (Ceremony.checkNamespace bearerArea false (canOverride := false))
    catch reason => throw (reason ++ ". --allow-shared-parent does not cover the read credential parent.")
    unless bearerArea != outArea && !begins bearerArea.toString (outArea.toString ++ "/") do
      throw "the read credential file must be outside --out"
  return notes

def run (keyPath folder : String) (input bearerPath : Option String) (allowShared : Bool) : Run String := do
  unless ← Secret.watchInterrupt do throw "could not install setup interruption handling"
  let out := Ceremony.withoutTrailingSlash folder
  let published ← IO.mkRef false
  let wroteBearers ← IO.mkRef false
  let started ← Std.Mutex.new (none : Option Nat)
  let other ← IO.mkRef false
  let action : Run String := do
    let key ← loadKey keyPath "coordinator key"
    let some pub ← Secret.publicKey key | throw "could not read the coordinator public key"
    let (value, codes) ← match input with
      | some path => fileInput path
      | none => interactive (hexEncode pub)
    try
      let spec ← Ceremony.Spec.read value
      unless spec.coordinator == hexEncode pub do throw "coordinator_auth_pubkey differs from --key"
      let notes ← output out bearerPath spec.readAuth allowShared
      unless Verifier.RecoverySequence.valid spec.lock do throw "invalid recovery timelock"
      if spec.network == "bitcoin" then if let some reason := spec.escapeRefusal then throw reason
      let record ← Ceremony.confirmLock spec
      Ceremony.confirmHold spec
      let (spec, peers) ← pair key codes spec
      let (manifest, assembly) ← spec.manifest (peers.map fun _ => "")
      let localValues ← spec.local
      let policy ← spec.walletPolicy assembly.template
      let independence ← match assembly.independence manifest spec.accounts with
        | .ok report => pure (report.render manifest.manifestHash)
        | .error refusal => throw s!"independence check refused ({refusal.code})"
      let configuration := Node.Configuration.render manifest localValues
      if let .error fault := Node.Configuration.parseUnsigned configuration.toUTF8 then throw fault.diagnostic.2
      let signatures ← peers.zipIdx.mapM fun (peer, index) => signature index peer manifest assembly configuration
      Coordinator.warn Ceremony.custody
      if let some reason := spec.escapeRefusal then Coordinator.warn (reason ++ ".")
      for line in Ceremony.advice spec do emit line
      emit configuration
      let digest := SetupWire.checkDigest configuration.toUTF8
      let code := SetupWire.checkCode digest
      emit s!"Check code {code}\nRead the values at one guardian and compare the code at every guardian.\nType yes if they all show this code."
      unless ← Secret.confirmLine "yes" do throw "guardian comparison was not confirmed"
      let some attempt ← Secret.randomBytes 32 | throw "could not draw a setup attempt"
      let bearers ← peers.mapM fun _ => do
        if !spec.readAuth then return none
        let some raw ← Secret.randomBytes 32 | throw "could not draw a read credential"
        let locked ← Secret.withBytes (α := Option Secret.Locked) raw (fun bytes => liftM (Secret.lockBytes bytes))
        return some (← need locked "could not lock a read credential")
      try
        prepareAll peers (hexEncode digest) attempt signatures bearers
        let nodes := (manifest.nodes.toList.zip signatures).toArray.map fun (node, endorsement) =>
          { node with channelEndorsement := endorsement }
        let manifest := { manifest with nodes }
        let endorsed := Node.Configuration.render manifest localValues
        Ceremony.publishSet out manifest endorsed policy
          ([("independence.txt", independence)] ++ record) published
        if let some path := bearerPath then
          writeBearers path bearers
          wroteBearers.set true
      finally
        for bearer in bearers do for secret in bearer do secret.wipe
      let vault ← Sealed.load (out / "sealed").toString
      let net ← Net.open vault (some key)
      startAll net peers attempt started other
      if ← Secret.interrupted then throw "setup interrupted"
      return "\n".intercalate (notes ++ [s!"Check code {code}", s!"Vault ready. Sealed set at {out / "sealed"}"])
    finally
      for code in codes do code.secret.wipe
  let reason ← match ← action.run.toBaseIO with
    | .ok (.ok report) => return report
    | .ok (.error reason) => pure reason
    | .error _ => pure "setup encountered an I/O failure"
  let reason ← if ← Secret.interrupted then pure "setup interrupted" else pure reason
  let mut next := []
  if ← other.get then
    next := ["Another setup run reached a guardian. Stop every guardian and begin again only if no other run has said that the vault is ready."]
  else if ← started.atomically (return (← get).isSome) then
    next := ["Stop every guardian and begin again only if no other run has said that the vault is ready."]
  else
    next := ["Setup started no guardian. Run setup again with the same coordinator key, the living guardians and a new output folder."]
  if ← published.get then
    next := next ++ [s!"Do not fund this set. Remove {out / "sealed"}."]
  if ← wroteBearers.get then
    for path in bearerPath do next := next ++ [s!"Remove the read credential file {path}."]
  throw (reason ++ "\n" ++ "\n".intercalate next)

end Operator.Setup
