import BtcCodec
import Verifier.CoreTransaction

namespace S25

open BtcCodec

def codecOutput (o : Output) : TxOut := ⟨o.amount, o.script⟩

theorem dustThresholdAt_agrees (rate : Nat) (script : Bytes) :
    dustThresholdAt rate script = BtcCodec.dustThresholdAt rate script := rfl

theorem aboveDust_agrees (rate : Nat) (o : Output) :
    aboveDust rate o = BtcCodec.aboveDust rate (codecOutput o) := rfl

def codecInput (i : Input) : TxIn :=
  ⟨⟨encodeLE 32 i.point.txid, i.point.index⟩, [], i.sequence⟩

def codecTx (t : UnsignedTx) : Tx :=
  ⟨t.version, t.inputs.map codecInput, t.outputs.map codecOutput, [], t.locktime⟩

def bip143Preimage (t : UnsignedTx) (f : InputFact) (scriptCode : Bytes) (i : Nat) : Bytes :=
  BtcCodec.bip143Preimage dsha256 (codecTx t) i scriptCode f.amount sighashAll

def bip143Digest (t : UnsignedTx) (f : InputFact) (i : Nat) : Bytes :=
  dsha256 (bip143Preimage t f f.witnessScript i)

def bip143SigningMessage (t : UnsignedTx) (f : InputFact) (i : Nat) : Digest :=
  if i < t.inputs.length then decodeLE (bip143Digest t f i).reverse else 0

open Verifier

theorem verifier_digest_agrees (t : Transaction) (x : TxInput) (i : Nat)
    (selected : t.inputs.toList[i]? = some x) (sc : ByteArray) (v : Nat) :
    (Sighash.prepare t).digest x sc v =
      toByteArray (dsha256 (BtcCodec.bip143Preimage dsha256 (Sighash.codecTx t) i
        (fromByteArray sc) v sighashAll)) := by
  have h : (Sighash.codecTx t).inputs[i]? = some (Sighash.codecInput x) := by
    simp [Sighash.codecTx, selected]
  rw [BtcCodec.bip143Preimage, h]
  rfl

theorem pack_agrees (t : UnsignedTx) : Sighash.codecTx (CoreTransaction.pack t) = codecTx t := by
  simp [CoreTransaction.pack, Sighash.codecTx, Sighash.codecInput, CoreTransaction.packInput,
    codecTx, codecInput, codecOutput, Function.comp_def, fromByteArray, toByteArray]

theorem node_digest_agrees (t : UnsignedTx) (f : InputFact) (i : Nat) (hi : i < t.inputs.length) :
    CoreTransaction.signingDigest t f i = some (toByteArray (bip143Digest t f i)) := by
  have h : (CoreTransaction.pack t).inputs.toList[i]? = some (CoreTransaction.packInput t.inputs[i]) := by
    simp [CoreTransaction.pack, List.getElem?_eq_getElem hi]
  simp only [CoreTransaction.signingDigest, List.head?_drop, List.getElem?_eq_getElem hi,
    bind, Option.bind, pure, verifier_digest_agrees _ _ _ h, pack_agrees]
  simp [bip143Digest, bip143Preimage, fromByteArray]

theorem bigValue_agrees (b : ByteArray) :
    Encoding.bigValue b = decodeLE b.data.toList.reverse := by
  let f := fun (n : Nat) (x : UInt8) => n * 256 + x.toNat
  have loop (i j acc : Nat) (h : j + i = b.size) :
      ByteArray.foldlM.loop (m := Id) (fun n x => pure (f n x)) b b.size (Nat.le_refl _) i j acc =
      (b.data.toList.drop j).foldl f acc := by
    have len : b.data.toList.length = b.size := by simp
    induction i generalizing j acc with
    | zero =>
      rw [ByteArray.foldlM.loop, dite_eq_right (by omega), List.drop_eq_nil_of_le (by omega)]
      rfl
    | succ i ih =>
      rw [ByteArray.foldlM.loop, dite_eq_left (by omega), List.drop_eq_getElem_cons (by omega),
        List.foldl_cons, Array.getElem_toList]
      exact ih (j+1) _ (by omega)
  have le (xs : Bytes) : decodeLE xs = xs.foldr (fun x n => f n x) 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [decodeLE, ih, List.foldr_cons]; simp [f, Nat.mul_comm, Nat.add_comm]
  rw [le, List.foldr_reverse]
  unfold Encoding.bigValue ByteArray.foldl ByteArray.foldlM
  simp only [dite_eq_left (Nat.le_refl _), Nat.sub_zero]
  exact loop _ 0 0 (Nat.zero_add _)

theorem node_signingMessage_agrees (t : UnsignedTx) (f : InputFact) (i : Nat) :
    ((CoreTransaction.signingDigest t f i).map Encoding.bigValue).getD 0 =
      bip143SigningMessage t f i := by
  by_cases hi : i < t.inputs.length
  · rw [node_digest_agrees t f i hi, Option.map_some, Option.getD_some, bigValue_agrees,
      bip143SigningMessage, ite_eq_left hi]
    simp only [toByteArray, List.toList_toArray]
  · rw [bip143SigningMessage, ite_eq_right hi, CoreTransaction.signingDigest,
      List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]
    rfl

theorem encode_decode_bytes (bs : Bytes) : encodeLE bs.length (decodeLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, encodeLE, decodeLE, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
      Nat.div_eq_of_lt x.toNat_lt, Nat.zero_add, ih]
    simp

structure SigningRequest where
  tx : UnsignedTx
  fact : InputFact
  idx : Nat

namespace SigningRequest

def preimage (r : SigningRequest) := bip143Preimage r.tx r.fact r.fact.witnessScript r.idx

structure Valid (r : SigningRequest) : Prop where
  wire : (codecTx r.tx).WellFormed
  ids : ∀ x ∈ r.tx.inputs, x.point.txid < 2^256
  index : r.idx < r.tx.inputs.length
  point : (r.tx.inputs[r.idx]'index).point = r.fact.point
  amount : r.fact.amount < 2^64
  script : r.fact.witnessScript.length < 2^64

structure Separated (a b : SigningRequest) : Prop where
  points : Separates dsha256 (prevoutBytes (codecTx a.tx)) (prevoutBytes (codecTx b.tx))
  sequences : Separates dsha256 (sequenceBytes (codecTx a.tx)) (sequenceBytes (codecTx b.tx))
  outputs : Separates dsha256 (outputBytes (codecTx a.tx)) (outputBytes (codecTx b.tx))
  outer : Separates dsha256 a.preimage b.preimage

def decodeInput (x : TxIn) : Input :=
  ⟨⟨decodeLE x.prevOut.txid, x.prevOut.vout⟩, x.sequence⟩

theorem decode_input (x : Input) (bound : x.point.txid < 2^256) : decodeInput (codecInput x) = x := by
  simp [decodeInput, codecInput, decodeLE_encodeLE (w := 32) bound]

theorem inputs_roundtrip {a : SigningRequest} (h : a.Valid) :
    (codecTx a.tx).inputs.map decodeInput = a.tx.inputs := by
  simp only [codecTx, List.map_map]
  exact (List.map_congr_left (g := id) (fun x mem => decode_input x (h.ids x mem))).trans (List.map_id _)

theorem selected_point {a : SigningRequest} (h : a.Valid) :
    ((codecTx a.tx).inputs[a.idx]?).map (fun i => (decodeInput i).point) = some a.fact.point := by
  simp only [codecTx, List.getElem?_map, List.getElem?_eq_getElem h.index, Option.map_some,
    decode_input _ (h.ids _ (List.getElem_mem h.index)), h.point]

theorem unsigned (t : UnsignedTx) : (codecTx t).Unsigned := by
  rintro i mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  rfl

end SigningRequest

theorem bip143_preimage_binds_outflow_and_script {a b : SigningRequest}
    (ha : a.Valid) (hb : b.Valid) (sep : a.Separated b)
    (equal : bip143SigningMessage a.tx a.fact a.idx = bip143SigningMessage b.tx b.fact b.idx) :
    a.tx = b.tx ∧ a.tx.outputs = b.tx.outputs ∧ a.fact.point = b.fact.point ∧
      a.fact.amount = b.fact.amount ∧ a.fact.witnessScript = b.fact.witnessScript := by
  simp only [bip143SigningMessage, ite_eq_left ha.index, ite_eq_left hb.index] at equal
  have digest : dsha256 a.preimage = dsha256 b.preimage := by
    have h := congrArg (encodeLE 32) equal
    have width (x : Bytes) : encodeLE 32 (decodeLE (dsha256 x).reverse) = (dsha256 x).reverse := by
      simpa only [List.length_reverse, dsha256_length] using encode_decode_bytes (dsha256 x).reverse
    unfold bip143Digest at h
    rw [width, width] at h
    exact List.reverse_inj.mp h
  obtain ⟨ver, lock, ins, outs, selected, sc, amount⟩ :=
    bip143_preimage_all_injective dsha256_length sep.points sep.sequences sep.outputs sep.outer
      ha.wire hb.wire (SigningRequest.unsigned _) (SigningRequest.unsigned _) (by simpa [codecTx] using ha.index)
      (by simpa [codecTx] using hb.index) ha.amount hb.amount ha.script hb.script digest
  have points := congrArg (Option.map (fun i => (SigningRequest.decodeInput i).point)) selected
  rw [SigningRequest.selected_point ha, SigningRequest.selected_point hb] at points
  have inputs := congrArg (List.map SigningRequest.decodeInput) ins
  rw [SigningRequest.inputs_roundtrip ha, SigningRequest.inputs_roundtrip hb] at inputs
  have outputs : a.tx.outputs = b.tx.outputs := by
    have h := congrArg (List.map (fun o => Output.mk o.scriptPubKey o.amount)) outs
    simpa [codecTx, codecOutput, Function.comp_def] using h
  refine ⟨?_, outputs, Option.some.inj points, amount, sc⟩
  simp only [codecTx] at ver lock
  change UnsignedTx.mk a.tx.version a.tx.locktime a.tx.inputs a.tx.outputs = b.tx
  rw [ver, lock, inputs, outputs]

/-- One real input and output, including a 32-byte witness program. -/
def exampleRequest : SigningRequest :=
  ⟨⟨2, 0, [⟨⟨10, 0⟩, 0xfffffffd⟩], [⟨[81], 950⟩]⟩,
    ⟨⟨10, 0⟩, 1000, 0 :: 32 :: sha256 [81], [81]⟩, 0⟩

theorem signing_premises_inhabited :
    exampleRequest.Valid ∧ exampleRequest.Separated exampleRequest ∧
    bip143SigningMessage exampleRequest.tx exampleRequest.fact 0 =
      bip143SigningMessage exampleRequest.tx exampleRequest.fact 0 := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  constructor
  · constructor <;> simp [exampleRequest, codecTx, codecInput, codecOutput, TxIn.WellFormed,
      OutPoint.WellFormed, TxOut.WellFormed]
  · simp [exampleRequest]
  all_goals first | rfl | decide

end S25
