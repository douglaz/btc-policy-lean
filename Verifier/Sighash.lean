import Verifier.Encoding
import Verifier.Transaction
import BtcCodec.Bip143

namespace Verifier.Sighash

open BtcCodec

def codecInput (x : TxInput) : TxIn :=
  ⟨⟨fromByteArray x.txid, x.vout⟩, fromByteArray x.scriptSig, x.sequence⟩

def codecTx (t : Transaction) : Tx :=
  ⟨t.version, t.inputs.toList.map codecInput,
    t.outputs.toList.map (fun o => ⟨o.amount, fromByteArray o.script⟩), [], t.lockTime⟩

structure All where
  version : Bytes
  prevouts : Bytes
  sequences : Bytes
  outputs : Bytes
  lockTime : Bytes

/-- Cache the three shared hashes once per transaction. -/
def prepare (tx : Transaction) : All :=
  let t := codecTx tx
  ⟨encodeLE 4 t.version, dsha256 (prevoutBytes t), dsha256 (sequenceBytes t),
    dsha256 (outputBytes t), encodeLE 4 t.lockTime⟩

def All.digest (common : All) (input : TxInput) (scriptCode : ByteArray) (amount : Nat) : ByteArray :=
  toByteArray (dsha256 (common.version ++ common.prevouts ++ common.sequences ++
    encodeOutPoint (codecInput input).prevOut ++ encodeVarBytes (fromByteArray scriptCode) ++
    encodeLE 8 amount ++ encodeLE 4 input.sequence ++ common.outputs ++ common.lockTime ++
    encodeLE 4 sighashAll))

end Verifier.Sighash
