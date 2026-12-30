import Verifier.BIP32
import Verifier.DescriptorGrammar
import Verifier.StrictJson

/-! `MAN-47` and `MAN-48`: the vault in BIP-388's terms. Each descriptor key is the `/0/0` child of an
extended public key, and `wallet-policy.json` names those keys for the devices that sign for the vault.
Everything here is public. -/

namespace Verifier.WalletPolicy

open DescriptorGrammar (Child)

/-- `MAN-47`: what an extended key with its origin must be. -/
inductive Fault where
  | notExtended | noOrigin | notHardened | wrongNetwork | path | children | parent
  deriving Repr

def Fault.reason : Fault → String
  | .notExtended => "not an extended public key with its origin and nothing after it"
  | .noOrigin => "its origin needs a master fingerprint and at least one path component"
  | .notHardened => "the last component of its origin's path is not hardened"
  | .wrongNetwork => "it is an extended key of another network"
  | .path => "its depth or child number is not that of its origin's path"
  | .children => "it has no /0/0 child: replace the account"
  | .parent => "not a compressed public key"

/-- The extended public key of one vault key, with its origin. -/
structure Account where
  /-- `MAN-39`'s rendering of the origin and the key. -/
  text : String
  fingerprint : ByteArray
  path : List Child
  parent : ByteArray
  middle : ByteArray
  /-- The definite key of the descriptor, the `/0/0` child. -/
  child : ByteArray

/-- `MAN-28`'s key set: the parent, its `/0` child and its `/0/0` child. -/
def Account.points (account : Account) : List String :=
  [account.parent, account.middle, account.child].map hexEncode

/-- `OPR-94`: the value of the definite key's derivation field: the fingerprint, then each step of the origin's
    path and the two steps to the child, little-endian. -/
def Account.derivation (account : Account) : ByteArray :=
  (account.path.map (fun step : Child => step.number.toNat) ++ [0, 0]).foldl (· ++ Encoding.le 4 ·) account.fingerprint

private def Account.make (text : String) (fingerprint : ByteArray) (path : List Child) (key : ExtendedPublicKey) :
    Except Fault Account := do
  let middle ← (key.deriveChild 0).mapError fun _ => .children
  let child ← (middle.deriveChild 0).mapError fun _ => .children
  return { text, fingerprint, path, parent := key.key, middle := middle.key, child := child.key }

/-- A person's key as `MAN-47` admits it, for the user key and the recovery keys. -/
def admit (flavor : ExtendedKeyFlavor) (text : String) : Except Fault Account := do
  let some key := DescriptorGrammar.parseKey text | throw .notExtended
  if key.hasPath then throw .notExtended
  let some extended := decodeExtendedPublicKey key.material | throw .notExtended
  unless (Secp.checkPoint extended.key).isOk do throw .notExtended
  unless extended.flavor == flavor do throw .wrongNetwork
  let some origin := key.origin | throw .noOrigin
  let some last := origin.path.getLast? | throw .noOrigin
  unless last.hardened do throw .notHardened
  unless extended.depth.toNat == origin.path.length && extended.childNumber == last.number do throw .path
  Account.make key.spelling ⟨origin.fingerprint⟩ origin.path extended

/-- A guardian's extended public key, made from its parent public key alone. The `/0` of its origin is a
    label: some devices refuse a key without an origin path. -/
def guardian (flavor : ExtendedKeyFlavor) (parent : ByteArray) : Except Fault Account := do
  unless (Secp.checkPoint parent).isOk do throw .parent
  let key : ExtendedPublicKey := { flavor, key := parent, chainCode := ExtendedPublicKey.guardianChainCode, depth := 0,
                                   parentFingerprint := ⟨Array.replicate 4 0⟩, childNumber := 0 }
  let some encoded := encodeExtendedPublicKey key | throw .parent
  let fingerprint := (hash160 parent).extract 0 4
  Account.make s!"[{hexEncode fingerprint}/0]{encoded}" fingerprint [⟨0, false⟩] key

def flavor (network : String) : ExtendedKeyFlavor := if network == "bitcoin" then .xpub else .tpub

/-- The descriptor's own numbers and keys, which the file must repeat. -/
structure Shape where
  threshold : Nat
  timelock : Nat
  user : String
  nodes : List String
  recovery : List String

/-- `MAN-48`'s canonical bytes. No text in it needs an escape. -/
def render (shape : Shape) (keys : List String) : String :=
  let at' := fun (index : Nat) => s!"@{index}/**"
  let n := shape.nodes.length
  let list := fun (start count : Nat) => ",".intercalate ((List.range count).map (at' <| start + ·))
  let template := s!"wsh(or_i(and_v(v:pk({at' 0}),multi({shape.threshold},{list 1 n}))," ++
    s!"and_v(v:older({shape.timelock}),multi(2,{list (n + 1) 3}))))"
  let quoted := fun (text : String) => "\"" ++ text ++ "\""
  "{\"descriptor_template\":" ++ quoted template ++ ",\"keys\":[" ++ ",".intercalate (keys.map quoted) ++ "]}"

inductive Error where
  | json | members | count
  | key (index : Nat) (reason : Fault)
  | keyText (index : Nat)
  | child (index : Nat)
  | notCanonical
  deriving Repr

def Error.code : Error → String
  | .json => "json"
  | .members => "members"
  | .count => "key-count"
  | .key index _ => s!"key:{index}"
  | .keyText index => s!"key-text:{index}"
  | .child index => s!"child:{index}"
  | .notCanonical => "not-canonical"

/-- `MAN-48`'s check of the file's text against the sealed descriptor. The accounts come in the order of
    the descriptor's keys: the user's, the guardians', the recovery keys'. -/
def check (flavor : ExtendedKeyFlavor) (shape : Shape) (text : String) : Except Error (List Account) := do
  let .ok (.object members) := StrictJson.parse text | throw .json
  let find (name : String) : Option StrictJson.Value := (members.find? (·.1 == name)).map (·.2)
  let (some (.string _), some (.array keys), 2) := (find "descriptor_template", find "keys", members.size)
    | throw .members
  let sealedKeys := shape.user :: shape.nodes ++ shape.recovery
  unless keys.size == sealedKeys.length do throw .count
  let mut accounts := []
  for ((key, definite), index) in (keys.toList.zip sealedKeys).zipIdx do
    let .string key := key | throw .members
    let account ← Except.mapError (Error.key index) <|
      if 0 < index && index ≤ shape.nodes.length then do
        let some parsed := (DescriptorGrammar.parseKey key).bind (decodeExtendedPublicKey ·.material)
          | throw .notExtended
        guardian flavor parsed.key
      else admit flavor key
    unless account.text == key do throw (.keyText index)
    unless hexEncode account.child == definite do throw (.child index)
    accounts := accounts ++ [account]
  unless render shape (accounts.map (·.text)) == text do throw .notCanonical
  return accounts

end Verifier.WalletPolicy
