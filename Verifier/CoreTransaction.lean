import S25Core.Transaction
import Verifier.Encoding
import Verifier.Sighash

namespace Verifier.CoreTransaction

open Encoding

def txidNumber (bytes : ByteArray) : Nat :=
  bytes.data.foldr (fun byte value => value * 256 + byte.toNat) 0

def unpack (transaction : Transaction) : S25.UnsignedTx :=
  { version := transaction.version
    locktime := transaction.lockTime
    inputs := transaction.inputs.toList.map fun input =>
      ⟨⟨txidNumber input.txid, input.vout⟩, input.sequence⟩
    outputs := transaction.outputs.toList.map fun output => ⟨output.script.data.toList, output.amount⟩ }

def packInput (input : S25.Input) : TxInput :=
  ⟨BtcCodec.toByteArray (BtcCodec.encodeLE 32 input.point.txid), input.point.index, .empty, input.sequence⟩

def pack (transaction : S25.UnsignedTx) : Transaction :=
  { version := transaction.version
    lockTime := transaction.locktime
    inputs := transaction.inputs.toArray.map packInput
    outputs := transaction.outputs.toArray.map fun output => ⟨output.amount, ⟨output.script.toArray⟩⟩
    hasWitness := false }

private def prefixed (bytes : ByteArray) : ByteArray :=
  compactSize bytes.size ++ bytes

private def inputs (tx : S25.UnsignedTx) : ByteArray :=
  let count := compactSize tx.inputs.length
  tx.inputs.foldl (fun bytes input =>
    bytes ++ le 32 input.point.txid ++ le 4 input.point.index ++ ⟨#[0]⟩ ++ le 4 input.sequence) count

private def outputs (tx : S25.UnsignedTx) : ByteArray :=
  let count := compactSize tx.outputs.length
  tx.outputs.foldl (fun bytes output => bytes ++ le 8 output.amount ++ prefixed ⟨output.script.toArray⟩) count

def unsignedBytes (tx : S25.UnsignedTx) : ByteArray :=
  le 4 tx.version ++ inputs tx ++ outputs tx ++ le 4 tx.locktime

def txid (tx : S25.UnsignedTx) : S25.Digest :=
  txidNumber (doubleSha256 (unsignedBytes tx))

/-- CHN-25 uses internal-order txids and big-endian integer fields. -/
def commitmentBytes (c : S25.Commitment) : ByteArray :=
  let tx := c.unsigned
  let ins := tx.inputs.foldl (fun out i =>
    out ++ le 32 i.point.txid ++ be 4 i.point.index ++ be 4 i.sequence) (be 4 tx.inputs.length)
  let outs := tx.outputs.foldl (fun out o =>
    out ++ be 4 o.script.length ++ ⟨o.script.toArray⟩ ++ be 8 o.amount) (be 4 tx.outputs.length)
  be 32 c.wallet ++ be 4 tx.version ++ be 4 tx.locktime ++ ins ++ outs ++
    be 8 c.fee ++ be 8 c.expiry ++ be 4 c.policyVersion

def commitmentHash (c : S25.Commitment) : S25.Digest :=
  bigValue (sha256 (commitmentBytes c))

def signingDigest (tx : S25.UnsignedTx) (fact : S25.InputFact) (index : Nat) : Option ByteArray := do
  let input ← (tx.inputs.drop index).head?
  return (Sighash.prepare (pack tx)).digest (packInput input) ⟨fact.witnessScript.toArray⟩ fact.amount

def userSignatureHash (signatures : List S25.Signature) : S25.Digest :=
  let message := signatures.foldl (fun out sig => out ++ le 4 (sig.length - 1) ++ ⟨sig.toArray⟩) .empty
  bigValue (taggedHash "btc-policy/user-sig-hash/v0" message)

end Verifier.CoreTransaction
