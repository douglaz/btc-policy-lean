import Verifier.Encoding
import Verifier.Transaction

namespace Verifier.Sighash

open Encoding (le compactSize)

private def varBytes (bytes : ByteArray) : ByteArray :=
  compactSize bytes.size ++ bytes

private def outpoint (input : TxInput) : ByteArray :=
  input.txid ++ le 4 input.vout

private def txout (output : TxOutput) : ByteArray :=
  le 8 output.amount ++ varBytes output.script

structure All where
  version : ByteArray
  prevouts : ByteArray
  sequences : ByteArray
  outputs : ByteArray
  lockTime : ByteArray

/-- The BIP143 SIGHASH_ALL components shared by every input. -/
def prepare (tx : Transaction) : All :=
  { version := le 4 tx.version
    prevouts := doubleSha256 (tx.inputs.foldl (fun bytes input => bytes ++ outpoint input) ByteArray.empty)
    sequences := doubleSha256 (tx.inputs.foldl (fun bytes input => bytes ++ le 4 input.sequence) ByteArray.empty)
    outputs := doubleSha256 (tx.outputs.foldl (fun bytes output => bytes ++ txout output) ByteArray.empty)
    lockTime := le 4 tx.lockTime }

def All.digest (common : All) (input : TxInput) (scriptCode : ByteArray) (amount : Nat) : ByteArray :=
  doubleSha256 (common.version ++ common.prevouts ++ common.sequences ++ outpoint input ++
    varBytes scriptCode ++ le 8 amount ++ le 4 input.sequence ++ common.outputs ++
    common.lockTime ++ le 4 1)

end Verifier.Sighash
