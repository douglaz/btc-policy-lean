import Operator.Ceremony
import Node.SetupWire

namespace Tests.NodeTest.Setup

open Verifier Node Operator

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def take (result : Run α) : IO α := do
  match ← result.run with
  | .ok value => return value
  | .error error => throw (IO.userError error)

def vectors (path vectorPath : System.FilePath) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile (path / "setup" / "configuration.toml")
  let (vectors, binding) ← take do
    let all ← Json.parse (← IO.FS.readFile vectorPath) "setup vectors"
    return (← need (Json.field all "setup") "no setup vectors", ← need (Json.field all "bindings") "no binding vectors")
  let (codes, accepted, refused, bundles) ← take do
    let codes ← need (Json.field vectors "codes") "no setup codes"
    return (codes, ← Json.list codes "accepted", ← Json.list codes "refused", ← Json.list vectors "bundles")
  for entry in accepted do
    let (code, pinned, key, secret) ← take do
      return (← Json.str entry "code", ← Json.strings entry "endpoints",
        ← Json.str entry "tls_key", ← Json.str entry "secret")
    let some parsed ← SetupWire.readCode code.toUTF8 | throw (IO.userError "published pairing code was refused")
    try
      let actual ← parsed.secret.withBytes fun raw => pure (hexEncode raw)
      check (pinned == parsed.endpoints && key == hexEncode parsed.tlsKey && secret == actual)
        "published pairing code decoded differently"
      SetupWire.makeCode pinned parsed.tlsKey parsed.secret fun printed =>
        check (printed == code.toUTF8) "published pairing code encoded differently"
    finally parsed.secret.wipe
  discard (pure codes : IO StrictJson.Value)
  for entry in refused do
    let code ← take (Json.str entry "code")
    check (← Option.isNone <$> SetupWire.readCode code.toUTF8) "bad published pairing code was accepted"
  let made ← take do
    let given ← Json.parse (← IO.FS.readFile (path / "setup" / "input.json")) "published setup input"
    let spec ← Ceremony.Spec.read given
    let endpoints ← (← Json.strings given "guardians").mapM fun entry => do
      let some code ← SetupWire.readCode entry.toUTF8 | throw "a published input guardian code was refused"
      code.secret.wipe
      return code.endpoints
    let guardians ← (bundles.zip endpoints).zipIdx.mapM fun ((bundle, addresses), index) =>
      Ceremony.guardian none bundle addresses index
    let spec := { spec with guardians := guardians.mergeSort (·.signing ≤ ·.signing) }
    let (manifest, _) ← spec.manifest (guardians.map (fun _ => ""))
    return Configuration.render manifest (← spec.local)
  check (bytes == made.toUTF8 && (Configuration.parseUnsigned bytes).isOk)
    "WIR-15 configuration differs from the published vector"
  let digest := SetupWire.checkDigest bytes
  let (expectedDigest, expectedCode, attempt, expectedAttempt) ← take do
    return (← Json.str vectors "check_digest", ← Json.str vectors "check_code",
      ← hexBytes (← Json.str vectors "attempt") 32 "attempt", ← Json.str vectors "setup_attempt")
  check (expectedDigest == hexEncode digest && expectedCode == SetupWire.checkCode digest)
    "WIR-47 check digest or code differs"
  check (expectedAttempt == SetupWire.attemptHash attempt) "WIR-47 setup attempt differs"
  let (guardian, coordinator, cases) ← take do
    let guardian ← hexBytes (← Json.str binding "guardian") 32 "guardian TLS key"
    let coordinator ← hexBytes (← Json.str binding "coordinator") 33 "coordinator auth key"
    return (guardian, coordinator, ← Json.list binding "cases")
  for entry in cases do
    let (name, present, bound) ← take do
      let name ← Json.str entry "name"
      let present ← hexBytes (← Json.str entry "presented") 96 "certificate key and proof"
      let some (.bool bound) := Json.field entry "bound" | throw "no binding verdict"
      return (name, present, bound)
    check (SetupWire.binds guardian present coordinator == bound) s!"WIR-47 binding verdict differs for {name}"
  let keyFile := (vectorPath.parent.getD "." / "redrawn-key").toString
  let draws ← IO.mkRef 0
  let secondWasExclusive ← IO.mkRef false
  let generated ← take <| Operator.newKey keyFile do
    let index ← draws.modifyGet fun index => (index, index + 1)
    if index == 0 then return some (Secret.buffer (32 + index))
    secondWasExclusive.set (← Secret.pathAbsent keyFile)
    return some (Encoding.be 32 index)
  check ((← draws.get) == 2 && (← secondWasExclusive.get) &&
      generated.startsWith "pubkey 0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
    "key new wrote before drawing a usable scalar"
  IO.println "Setup vectors passed"
  return 0

end Tests.NodeTest.Setup
