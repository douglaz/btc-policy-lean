import Std.Data.HashMap
import Verifier.BIP32
import Verifier.DescriptorGrammar
import Verifier.Encoding
import Verifier.Psbt

namespace Verifier.DestinationScript

open DescriptorGrammar

inductive Error where
  | descriptor (reason : DescriptorGrammar.Error)
  | derivation (reason : ExtendedPublicKey.DerivationError)
  | keyEncoding | path | missingKey | hash
  deriving Repr

private abbrev Derive := OptionT (Except Error)

private def unavailable : Derive α := OptionT.mk (.ok none)

private def requireValue (value : Option α) (error : Error) : Derive α :=
  match value with
  | some value => pure value
  | none => OptionT.mk (.error error)

private def bip32 (value : Except ExtendedPublicKey.DerivationError α) : Derive α :=
  match value with
  | .ok value => pure value
  | .error .notDerivable => unavailable
  | .error reason => OptionT.mk (.error (.derivation reason))

private def push (bytes : ByteArray) : ByteArray :=
  (ByteArray.empty.push bytes.size.toUInt8) ++ bytes

private def number (n : Nat) : ByteArray := Id.run do
  if n == 0 then return ⟨#[0]⟩
  if n ≤ 16 then return ⟨#[0x50 + n.toUInt8]⟩
  let mut remaining := n
  let mut bytes := ByteArray.empty
  while remaining != 0 do
    bytes := bytes.push remaining.toUInt8
    remaining := remaining / 256
  if bytes.data.getD (bytes.size - 1) 0 ≥ 0x80 then bytes := bytes.push 0
  return push bytes

private def pkh (key : ByteArray) : ByteArray :=
  ⟨#[0x76, 0xa9, 20]⟩ ++ hash160 key ++ ⟨#[0x88, 0xac]⟩

private def wpkh (key : ByteArray) : ByteArray := ⟨#[0, 20]⟩ ++ hash160 key

private def sh (script : ByteArray) : ByteArray := (⟨#[0xa9, 20]⟩ ++ hash160 script).push 0x87

private def multisig (sorted : Bool) (threshold : Nat) (keys : List ByteArray) : ByteArray :=
  let ordered := if sorted then keys.mergeSort (fun a b => compare a.data b.data != .gt) else keys
  let body := ordered.foldl (fun script key => script ++ push key) (number threshold)
  (body ++ number keys.length).push 0xae

private def verify (script : ByteArray) : ByteArray :=
  -- These are terminal opcodes of fragments. Timelocks and ENDIF need an explicit VERIFY.
  let last := script.data.getD (script.size - 1) 0
  match last with
  | 0x87 | 0x9c | 0xac | 0xae =>
    (script.extract 0 (script.size - 1)).push (last + 1)
  | _ => script.push 0x69

private def hashlock (kind : HashKind) (digest : ByteArray) : ByteArray :=
  let opcode : UInt8 := match kind with
    | .ripemd160 => 0xa6
    | .sha256 => 0xa8
    | .hash160 => 0xa9
    | .hash256 => 0xaa
  (⟨#[0x82, 1, 32, 0x88, opcode]⟩ ++ push digest).push 0x87

private def join (parts : List ByteArray) : ByteArray := parts.foldl (· ++ ·) .empty

/-- The translation table of BIP-379. In a tapscript `key` gives the 32 bytes of the x coordinate. -/
private def script (key : Key → Derive ByteArray) : Script → Derive ByteArray
  | .zero => pure ⟨#[0]⟩
  | .one => pure ⟨#[0x51]⟩
  | .pkK k => push <$> key k
  | .pkH k => return (pkh (← key k)).extract 0 24
  | .pk k => return (push (← key k)).push 0xac
  | .pkh k => pkh <$> key k
  | .multi t keys => multisig false t <$> keys.mapM key
  | .sortedmulti t keys => multisig true t <$> keys.mapM key
  | .multiA t keys => do
    let parts ← keys.zipIdx.mapM fun (k, index) => return (push (← key k)).push (if index == 0 then 0xac else 0xba)
    return (join parts ++ number t).push 0x9c
  | .older lock => pure ((number lock).push 0xb2)
  | .after lock => pure ((number lock).push 0xb1)
  | .hash kind digest => return hashlock kind (← requireValue (hexDecode digest) .hash)
  | .verify child => verify <$> script key child
  | .wrap wrapper child => do
    let x ← script key child
    return match wrapper with
      | .a => (⟨#[0x6b]⟩ ++ x).push 0x6c
      | .s => ⟨#[0x7c]⟩ ++ x
      | .c => x.push 0xac
      | .d => (⟨#[0x76, 0x63]⟩ ++ x).push 0x68
      | .j => (⟨#[0x82, 0x92, 0x63]⟩ ++ x).push 0x68
      | .n => x.push 0x92
  | .pair kind left right => do
    let x ← script key left
    let y ← script key right
    return match kind with
      | .andV => x ++ y
      | .andB => (x ++ y).push 0x9a
      | .orB => (x ++ y).push 0x9b
      | .orC => (x.push 0x64 ++ y).push 0x68
      | .orD => (x ++ ⟨#[0x73, 0x64]⟩ ++ y).push 0x68
      | .orI => ((⟨#[0x63]⟩ ++ x).push 0x67 ++ y).push 0x68
  | .andOr condition left right => do
    let x ← script key condition
    let y ← script key left
    let z ← script key right
    return ((x.push 0x64 ++ z).push 0x67 ++ y).push 0x68
  | .thresh t children => do
    let parts ← (children.map (script key)).mapM id
    let sum := parts.zipIdx.map fun (part, index) => if index == 0 then part else part.push 0x93
    return (join sum ++ number t).push 0x87

private def tagged (tag : String) (message : ByteArray) : ByteArray :=
  let tag := sha256 tag.toUTF8
  sha256 (tag ++ tag ++ message)

private def xOnly (key : ByteArray) : ByteArray := key.extract 1 33

/-- The Merkle root of BIP-341 over leaves of version 0xc0. -/
private def root (key : Key → Derive ByteArray) : Tree → Derive ByteArray
  | .leaf body => do
    let script ← script (xOnly <$> key ·) body
    return tagged "TapLeaf" (⟨#[0xc0]⟩ ++ Encoding.compactSize script.size ++ script)
  | .branch left right => do
    let x ← root key left
    let y ← root key right
    return tagged "TapBranch" (if compare x.data y.data == .gt then y ++ x else x ++ y)

/-- BIP-341's output key. The internal key counts as the point with an even y coordinate. -/
private def taproot (internal root : ByteArray) : Derive ByteArray :=
  let x := xOnly internal
  match Secp.tweakAdd (⟨#[2]⟩ ++ x) (tagged "TapTweak" (x ++ root)) with
  | .ok point => pure (⟨#[0x51, 32]⟩ ++ xOnly point)
  | .error .notDerivable => unavailable
  | .error (.shim reason) => OptionT.mk (.error (.derivation (.shim reason)))

private def compile (key : Key → Derive ByteArray) : Output → Derive ByteArray
  | .bare body => script key body
  | .wpkh k => wpkh <$> key k
  | .wsh body => p2wsh <$> script key body
  | .shWpkh k => (sh ∘ wpkh) <$> key k
  | .shWsh body => (sh ∘ p2wsh) <$> script key body
  | .shSortedmulti t keys => (sh ∘ multisig true t) <$> keys.mapM key
  | .tr k none => do taproot (← key k) .empty
  | .tr k (some leaves) => do taproot (← key k) (← root key leaves)

structure Path where
  output : Output
  branch : Nat

def Path.wildcard (path : Path) : Bool := path.output.keys.any (·.wildcard != .none)

/-- All keys carrying a tuple select the same alternative number. -/
def expand (output : Output) : Array Path := Id.run do
  let count := (output.keys.findSome? Key.multipathLength).getD 1
  return (Array.range count).map fun branch => ⟨output, branch⟩

def Path.steps (path : Path) (key : Key) : Option (Array UInt32) :=
  key.path.toArray.mapM fun
    | .child child => some child.number
    | .multipath children => ((children.drop path.branch).head?).map Child.number

private inductive PreparedKey where
  | fixed (key : ByteArray)
  | ranged (parent : ExtendedPublicKey)

structure Prepared where
  private output : Output
  private keys : Std.HashMap String PreparedKey

private def Path.preparePrefix (path : Path) : Derive Prepared := do
  let mut keys := {}
  for key in path.output.keys do
    if !keys.contains key.spelling then
      let steps ← requireValue (path.steps key) .path
      let prepared ← if key.isExtended then do
        let extended ← requireValue (decodeExtendedPublicKey key.material) .keyEncoding
        let parent ← bip32 (extended.derivePath steps)
        pure (if key.wildcard == .none then PreparedKey.fixed parent.key else .ranged parent)
      else
        PreparedKey.fixed <$> requireValue (hexDecode key.material) .keyEncoding
      keys := keys.insert key.spelling prepared
  return ⟨path.output, keys⟩

def Path.prepare (path : Path) : Except Error (Option Prepared) := do
  -- A hardened step makes the whole single path unavailable, irrespective of its other keys.
  for key in path.output.keys do
    let some steps := path.steps key | throw .path
    if key.wildcard == .hardened || steps.any (· ≥ 0x80000000) then return none
  path.preparePrefix.run

private def Prepared.key (prepared : Prepared) (index : Nat) (key : Key) : Derive ByteArray := do
  match ← requireValue (prepared.keys.get? key.spelling) .missingKey with
  | .fixed bytes => pure bytes
  | .ranged parent =>
    if index ≥ 0x80000000 then unavailable
    else (·.key) <$> bip32 (parent.deriveChild index.toUInt32)

def Prepared.derive (prepared : Prepared) (index : Nat) : Except Error (Option ByteArray) :=
  (compile (prepared.key index) prepared.output).run

/-- The witness script of a `wsh` output at an index, and the public key of each key expression in it. -/
def Path.witness (path : Path) (index : Nat) : Except Error (Option (ByteArray × List (Key × ByteArray))) := do
  let .wsh body := path.output | return none
  let some prepared ← path.prepare | return none
  let parts : Derive (ByteArray × List (Key × ByteArray)) := do
    let keys ← body.keys.mapM fun key => return (key, ← prepared.key index key)
    return (← script (prepared.key index) body, keys)
  parts.run

def Path.derive (path : Path) (index : Nat) : Except Error (Option ByteArray) := do
  if (!path.wildcard && index != 0) || index ≥ 0x80000000 then return none
  let some prepared ← path.prepare | return none
  prepared.derive index

end Verifier.DestinationScript
