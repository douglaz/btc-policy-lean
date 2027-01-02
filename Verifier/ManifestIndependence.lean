import Verifier.DestinationScript
import Verifier.WalletPolicy
import Std.Data.HashMap
import Std.Data.HashSet

namespace Verifier.ManifestIndependence

open DescriptorGrammar DestinationScript

inductive Error where
  | descriptor | unranged | fingerprint | derivation | intersection
  deriving Repr

/-- One key expression as the check scanned it: the public ancestors it discloses, in path order,
    and the child keys derived over the sealed range on every branch. -/
structure Scan where
  expression : String
  fingerprint : Option String
  /-- Each branch's steps after the supplied key, as numbers. -/
  branches : List (List UInt32)
  ranged : Bool
  ancestors : List String
  derived : Nat
  /-- Every scanned key under its x coordinate. -/
  private points : Std.HashMap String String

/-- `MAN-28`'s evidence. It exists only for a set the check accepted. -/
structure Report where
  maxIndex : Nat
  cosigners : List Scan
  roles : List (String × String)
  /-- The Hot keys, each with the position of its descriptor in the sealed allowlist. -/
  hot : List (Nat × Scan)
  /-- Under the option of `MAN-47`, each vault key with its role. -/
  accounts : List (String × WalletPolicy.Account)

/-- The descriptors reaching this check passed `checkDestination`, which owns `MAN-39`'s depth. -/
private def parse (text : String) : Except Error Output :=
  (DescriptorGrammar.parse text (cold := true)).map (·.output) |>.mapError (fun _ => .descriptor)

/-- `MAN-28` compares x coordinates: whoever can sign for a key can sign for its negation. `key` is the hex
    text of a compressed key. -/
private def xOf (key : String) : String := (key.drop 2).toString

private def scan (output : Output) (key : Key) (maxIndex : Nat) : Except Error Scan := do
  let expression := key.spelling
  let fingerprint := key.origin.map (hexEncode ⟨·.fingerprint⟩)
  let ranged := key.wildcard != .none
  if !key.isExtended then
    return { expression, fingerprint, branches := [], ranged, ancestors := [key.material], derived := 0
             points := Std.HashMap.ofList [(xOf key.material, key.material)] }
  let some root := decodeExtendedPublicKey key.material | throw .descriptor
  if key.wildcard == .hardened then throw .derivation
  let mut branches := []
  let mut ancestors := [hexEncode root.key]
  let mut derived := 0
  let mut points := Std.HashMap.ofList [(xOf (hexEncode root.key), hexEncode root.key)]
  for branch in [:key.multipathLength.getD 1] do
    let some steps := (Path.mk output branch).steps key | throw .derivation
    branches := branches ++ [steps.toList]
    let mut parent := root
    for step in steps do
      parent ← (parent.deriveChild step).mapError (fun _ => .derivation)
      let point := hexEncode parent.key
      unless ancestors.contains point do ancestors := ancestors ++ [point]
      points := points.insert (xOf point) point
    if key.wildcard == .unhardened then
      for index in [:min (maxIndex + 1) (2^31)] do
        match parent.deriveChild index.toUInt32 with
        | .ok child =>
          derived := derived + 1
          let point := hexEncode child.key
          points := points.insert (xOf point) point
        | .error .notDerivable => pure ()
        | .error _ => throw .derivation
  return { expression, fingerprint, branches, ranged, ancestors, derived, points }

/-- `MAN-26`: repeated uses of one key expression name one key, in first-occurrence order. -/
private def distinctKeys (output : Output) : List Key :=
  output.keys.foldl (fun keys key => if keys.any (·.spelling == key.spelling) then keys else keys ++ [key]) []

/-- `MAN-28` compares available public points over every branch and the entire sealed range, each two
    escape cosigners' among them: an origin is supplied, so one key under two would count as two.
    A shared origin fingerprint is sufficient for refusal. `accounts` are the vault keys under the
    option of `MAN-47`: the user's, the guardians', then the three recovery keys. Their ancestors are
    compared as well, and their fingerprints. The user and the guardians may share one with a Hot key. -/
def report (escape : String) (hot : Array String) (roles : List (String × String)) (maxIndex : Nat)
    (accounts : List (String × WalletPolicy.Account) := []) : Except Error Report := do
  let escape ← parse escape
  let hot ← hot.toList.mapM parse
  let cosigners := distinctKeys escape
  if cosigners.isEmpty || cosigners.any (fun key =>
      !key.isExtended || key.wildcard != .unhardened || !key.hasOrigin) then
    throw .unranged
  let fingerprints := cosigners.filterMap (fun key => key.origin.map (·.fingerprint))
  let hotOrigins := hot.flatMap (fun output =>
    output.keys.filterMap (fun key => key.origin.map (·.fingerprint)))
  if fingerprints.eraseDups != fingerprints || fingerprints.any hotOrigins.contains then
    throw .fingerprint
  let owned := accounts.map (·.2.fingerprint.data)
  let recovery := owned.drop (owned.length - 3)
  if owned.eraseDups != owned || owned.any fingerprints.contains || recovery.any hotOrigins.contains then
    throw .fingerprint
  let points := accounts.flatMap (·.2.points.map xOf)
  if points.eraseDups != points || roles.any fun (role, key) => role == "coordinator" && points.contains (xOf key) then
    throw .intersection
  let cosigners ← cosigners.mapM (scan escape · maxIndex)
  let mut held : Std.HashSet String := {}
  for cosigner in cosigners do
    if cosigner.points.any fun x _ => held.contains x then throw .intersection
    held := held.insertMany cosigner.points.keys
  if roles.any (held.contains <| xOf ·.2) || points.any held.contains then throw .intersection
  let mut scanned := []
  for (output, index) in hot.zipIdx do
    for key in distinctKeys output do
      let found ← scan output key maxIndex
      if found.points.any (fun x _ => held.contains x) || points.any found.points.contains then throw .intersection
      scanned := scanned ++ [(index, found)]
  return { maxIndex, cosigners, roles, hot := scanned, accounts }

def check (escape : String) (hot : Array String) (roles : List (String × String)) (maxIndex : Nat) :
    Except Error Unit :=
  discard (report escape hot roles maxIndex)

private def Scan.lines (scan : Scan) (maxIndex : Nat) : List String :=
  let branch := fun (steps : List UInt32) =>
    "/".intercalate ("<key>" :: steps.map (toString ·.toNat) ++ if scan.ranged then ["*"] else [])
  let derived := (scan.points.values.filter (!scan.ancestors.contains ·)).mergeSort (· ≤ ·)
  [s!"  key_expression {scan.expression}",
   s!"  master_fingerprint {scan.fingerprint.getD "none supplied"}"] ++
  scan.branches.zipIdx.map (fun (steps, index) => s!"  branch[{index}] {branch steps}" ++
    if scan.ranged then s!", indexes 0 to {maxIndex}" else "") ++
  scan.ancestors.map (s!"  supplied_or_ancestor_key {·}") ++
  [s!"  derived_keys {scan.derived}"] ++ derived.map (s!"  derived_key {·}")

/-- What the check cannot establish (`MAN-28`). -/
private def limits : List String :=
  ["This check does not establish seed independence or physical device separation.",
   "Keys of one seed at unrelated paths cannot be linked from public data.",
   "Origins and fingerprints are supplied by the Operator. They are not proof of where a key was made.",
   "Ancestor keys that an extended public key does not disclose cannot be recovered or compared.",
   "One cosigner's extended key can be an unhardened child of the key that another cosigner shows under another " ++
     "fingerprint. Whoever holds the parent's private key then holds both, and the compared keys need not meet.",
   "Whether two keys are held on separate devices cannot be verified.",
   "The fingerprint comparison is defence in depth, not proof of independent custody."]

/-- A vault key's ancestors and fingerprint, and whether a Hot descriptor names that fingerprint too. -/
private def Report.account (report : Report) (role : String) (account : WalletPolicy.Account) : List String :=
  let fingerprint := hexEncode account.fingerprint
  let shared := report.hot.filterMap fun (index, scan) =>
    if scan.fingerprint == some fingerprint then some index else none
  [s!"{role} master_fingerprint {fingerprint}", s!"{role} ancestor_key {hexEncode account.parent}",
   s!"{role} ancestor_key {hexEncode account.middle}"] ++
  shared.eraseDups.map (s!"{role} shares its master fingerprint with hot_allowlist[{·}]: recorded, not refused")

/-- The text of `independence.txt`. -/
def Report.render (report : Report) (generation : String) : String :=
  let cosigners := report.cosigners.zipIdx.flatMap fun (scan, index) =>
    s!"cosigner[{index}]" :: scan.lines report.maxIndex ++
      ["  verdict pass: no equal key and no shared master fingerprint"]
  let hot := report.hot.zipIdx.flatMap fun ((descriptor, scan), index) =>
    s!"hot_key[{index}] of hot_allowlist[{descriptor}]" :: scan.lines report.maxIndex
  let body := ["Escape wallet independence check", s!"manifest_hash {generation}",
      s!"scanned_range 0 to {report.maxIndex} inclusive, on every branch", "", "Escape cosigners"] ++ cosigners ++
    ["", "Keys compared with every cosigner"] ++ report.roles.map (fun (role, key) => s!"{role} {key}") ++
    report.accounts.flatMap (fun (role, account) => report.account role account) ++
    (if hot.isEmpty then ["hot_key none"] else hot) ++
    ["", s!"overall_verdict pass: {report.cosigners.length} cosigners checked", "", "Residual limits"] ++
    limits.map ("- " ++ ·)
  "\n".intercalate body ++ "\n"

end Verifier.ManifestIndependence
