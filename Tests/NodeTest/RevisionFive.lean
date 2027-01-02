import Node.Config
import Node.Envelope
import Node.PartialStore
import Tests.NodeTest.S25Ingress
import Tests.NodeTest.S25State

namespace Tests.NodeTest.RevisionFive

open Node Verifier

private def check (condition : Bool) (diagnostic : String) : IO Unit :=
  unless condition do throw (IO.userError diagnostic)

private def read (root : System.FilePath) (file : String) :=
  IO.FS.readBinFile (root / file)

/-- One sealed manifest, unsigned for its endorsement and then in a guardian's configuration,
    against the digest the vectors state for it. -/
private def manifest (root : System.FilePath) : IO Unit := do
  let hash := (← IO.FS.readFile (root / "manifest-hash.txt")).trimAscii.toString
  let .ok assembly := readAssembly (← IO.FS.readFile (root / "assembly.json"))
    | throw (IO.userError "revision-5 unsigned assembly refused")
  check (hexEncode assembly.manifestHash == hash) "assembly manifest hash"
  let .ok (_, vault) := Configuration.parseEndorsed (← read root "valid.toml")
    | throw (IO.userError "revision-5 endorsed startup inputs refused")
  check (hexEncode vault.manifestHash == hash) "startup manifest hash"

/-- `WIR-34`'s manifest is a hash vector: `MAN-51` refuses the escape wallet that it names on mainnet. -/
private def published (root : System.FilePath) : IO Unit := do
  let text ← IO.FS.readFile (root / "assembly.json")
  check (readAssembly text matches .error (.escapeWallet _)) "the published manifest was assembled"
  let .ok assembly := readAssembly text (cold := true)
    | throw (IO.userError "the published manifest was refused to Recovery")
  check (hexEncode assembly.manifestHash == (← IO.FS.readFile (root / "manifest-hash.txt")).trimAscii.toString)
    "published manifest hash"
  check (Configuration.parseEndorsed (← read root "valid.toml") matches .error (.sharedManifest _))
    "a guardian starts with the published manifest"

private def localCheck (root : System.FilePath) : IO Unit := do
  match Configuration.parseEndorsed (← read root "bad-local.toml") with
  | .error .holdAge => pure ()
  | _ => throw (IO.userError "shared-valid seal did not reach the local Hold check")

private def relay (root : System.FilePath) (kind : String) : IO Unit := do
  let wire := kind ++ ".json"
  let expected ← read root (kind ++ ".padded")
  let digest ← read root (kind ++ ".digest")
  let wallet ← read root "wallet.bin"
  let coordinator ← read root "coordinator.bin"
  let max := 1048576
  for spelling in [wire, kind ++ ".reordered"] do
    let raw ← read root spelling
    let verdict ← Wire.withRevisionFive raw fun body => do
      let req := body.revisionFive
      let bound := Framing.outerLength expected.size
      check ((req.padded (bound - 1)).isNone) "revision-5 Relay can exceed the sealed bound"
      let some bytes := req.padded bound | throw (IO.userError "revision-5 Relay refused an exact fit")
      Secret.withBytes bytes fun bytes => check (bytes == expected) "revision-5 padded bytes differ"
      req.withAuthDigest wallet fun actual => check (digest == actual) "revision-5 coordinator digest differs"
      let (verdict, _) ← Request.authenticateTagged wallet coordinator body false
      check (verdict == .valid) "revision-5 coordinator signature refused"
    check verdict.isOk "revision-5 request schema"
  let result ← Wire.withRevisionFiveRelay (← read root (kind ++ ".padded")) max (fun _ => pure ())
  check result.isOk "exact revision-5 Relay did not decode"
  for suffix in [".short", ".dirty-pad", ".wrong-order"] do
    let verdict ← Wire.withRevisionFiveRelay (← read root (kind ++ suffix)) max (fun _ => pure ())
    check (!verdict.isOk) "noncanonical revision-5 Relay was accepted"

private def envelope (root : System.FilePath) : IO Unit := do
  let wallet ← read root "wallet.bin"
  let manifest ← read root "manifest.bin"
  let signer ← read root "channel.bin"
  let identity : Envelope.Identity := ⟨1, wallet, manifest, [⟨⟨0, "", "", "", []⟩, .empty, signer⟩], false⟩
  let key ← S25Ingress.scalar 13
  let expected ← read root "partial.padded"
  check (expected.size == 562) "revision-5 partial fixture size"
  let matched ← PartialStore.withMessage expected (fun message => pure (message.signer == 0)) 5
  check (matched == some true) "canonical partial refused"
  let shortened := expected.extract 0 561
  let invalid ← PartialStore.withMessage shortened (fun _ => pure ()) 5
  check invalid.isNone "partial missing a pad byte was accepted"
  let header : Envelope.Header := ⟨5, wallet, manifest, 0, 1, ⟨Array.replicate 16 0x44⟩, 2^64-1⟩
  for (label, kind) in [("partial", "partial"), ("spend", "request"), ("refresh", "request")] do
    Secret.withBytes (← read root (label ++ ".padded")) fun padded =>
    Secret.withBytes (Envelope.encodeBase64 padded) fun encoded => do
      let wire ← read root (label ++ ".envelope")
      check (wire.size == Framing.outerLength padded.size) "revision-5 envelope length differs"
      let sent ← Envelope.sign key header kind encoded
      let some sent := sent | throw (IO.userError "revision-5 envelope could not be signed")
      Secret.withBytes sent fun sent => check (sent == wire) "revision-5 emitted envelope bytes differ"
      Secret.withBytes wire fun bytes => do
        let result ← Envelope.receive identity bytes (fun h label data => do
          check (h.protocol == 5 && label == kind.toUTF8) "received envelope metadata differs"
          check (data == encoded) "received envelope Base64 differs")
        check result.isOk "signed revision-5 envelope refused"
        let own ← Envelope.receive identity bytes (fun _ _ _ => pure ()) (bound := some 0)
        check own.isOk "a member's certificate did not carry its own envelope"
        let other ← Envelope.receive identity bytes (fun _ _ _ => pure ()) (bound := some 2)
        check (other matches .error .UNKNOWN_SENDER) "another member's certificate carried a signed envelope"
      Secret.withBytes (← read root (label ++ ".envelope-short")) fun bytes => do
        let result ← Envelope.receive identity bytes (fun _ _ _ => pure ())
        match result with
        | .error .MALFORMED_JSON => pure ()
        | _ => throw (IO.userError "revision-5 envelope accepted with a missing pad byte")
  Secret.withBytes (← read root "envelope.version") fun bytes => do
    let result ← Envelope.receive identity bytes (fun _ _ _ => pure ())
    match result with
    | .error .BAD_PROTOCOL_VERSION => pure ()
    | _ => throw (IO.userError "revision refusal did not precede signature verification")

def run (directory : String) : IO UInt32 := do
  let root := System.FilePath.mk directory
  manifest root
  published (root / "published")
  localCheck root
  Tests.NodeTest.S25State.startup (root / "valid.toml")
  relay root "spend"
  relay root "refresh"
  -- API-5: each decode bound admits its limit, over the decoded UTF-8 bytes.
  for file in ["bound-pin.json", "bound-pin-utf8.json", "bound-pin-escaped.json", "bound-nonce.json",
      "bound-coord-sig.json"] do
    let bytes ← read root file
    match ← Routes.readSign bytes.size (fun _ => pure bytes) with
    | .error _ => throw (IO.userError ("revision-5 decode refused a field at its bound: " ++ file))
    | .ok body => body.wipe
  for file in ["removed-rungs.json", "removed-clawback.json", "duplicate.json", "unknown.json", "bad-base64.json",
      "over-pin.json", "over-pin-utf8.json", "over-pin-escaped.json", "over-nonce.json", "over-coord-sig.json"] do
    let bytes ← read root file
    match ← Routes.readSign bytes.size (fun _ => pure bytes) with
    | .error reply => check (reply.status == 400) "wrong revision-5 signing schema status"
    | .ok body =>
      body.wipe
      throw (IO.userError "invalid revision-5 signing schema accepted")
  envelope root
  IO.println "Revision-5 assembly, startup checks, Relay and Partial vectors passed"
  return 0

end Tests.NodeTest.RevisionFive
