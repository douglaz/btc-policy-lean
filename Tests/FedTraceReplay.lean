import S25Exhibits.Fixtures
import S25Proofs.Bip143
import BtcCodec.Vectors

open S25 S25.Exhibits

namespace Replay

-- A public BIP-143 script fragment. Signatures, identities and backend evidence are fixtures.
def code : Bytes := ((Verifier.hexDecode
  "210255a9626aebf5e29c0e6538428ba0d1dcf6ca98ffdf086aa8ced5e0d0215ea465ac").getD .empty).data.toList
def vault : Bytes := 0 :: 32 :: BtcCodec.sha256 code
def pay (n : UInt8) : Bytes := 0 :: 20 :: List.replicate 20 n
def input (n : Nat) : InputFact := ⟨point n, 1000, vault, code⟩
def rules : Policy := { policy with
    vaultScripts := [(vault, code)], hotScripts := [pay 3],
    escapeScripts := [pay 4], hotMaxWindow := 850, hotWindow := 86400, dustRelay := 3000 }

def node (m : { m // m ∈ members }) (swap : Bool) : Config :=
  ⟨rules, m.val, {}, { crypto swap with signingMessage := bip143SigningMessage }, by decide, m.property⟩

def group (swap : Bool) : FederationConfig :=
  ⟨rules, members.attach.map (node · swap), rfl, by
    intro c mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl⟩

def spendPair (n : Nat) (nonce : UInt8) (expiry : Nat) : SpendRequest :=
  let signed := fun outputs tag =>
    let raw := member [input n] outputs tag
    { raw with userSigs := [fixtureSignature 99 (bip143SigningMessage raw.tx (input n) 0)] }
  { auth := auth nonce expiry, pin := [7],
    hot := signed [out (pay 3) 600, out vault 350] nonce,
    escape := signed [out (pay 4) 950] (nonce + 1) }

def first := spendPair 10 1 150
def sample (wall mono : Nat) : StepEnv :=
  timeEnv wall mono { chain with
    prevouts := [⟨input 10, some 80⟩, ⟨input 20, some 80⟩],
    watched := [input 10] }

abbrev Trace := List FederationAction

def submitSpend (n : Nat) (env : StepEnv) (r : SpendRequest) : Trace :=
  let owner := token (r.auth.nonce.headD 0).toNat
  [.attempt n env (.acquireSpendToken owner), .attempt n env (.ingressSpend owner r)]

def deliver (cfg : FederationConfig) (t : Trace) (src dst : Nat) (env : StepEnv) (partialMsg : Bool) :
    IO Trace := do
  let world := Federation.run cfg t
  let some (_, i) := world.inTransit.zipIdx.find? (fun (f, _) =>
    f.peer == src && f.recipient == dst && (match f.carrier with
      | .inl req => !partialMsg && req == .spend first
      | .inr _ => partialMsg)) | throw (IO.userError "missing frame")
  let hdr : ChannelHeader := {
    peer := src, authOk := true, sentAt := env.rawWall,
    nonce := t.length.toUInt8 :: List.replicate 15 0 }
  return t ++ [.deliver i hdr (token t.length .channel) env]

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError ("replay failed: " ++ name))
  IO.println ("passed " ++ name)

def send (swap : Bool) (start : Trace) (wall mono : Nat) : IO Trace := do
  let cfg := group swap
  let id := if swap then escapeId first else hotId first
  let env := sample wall mono
  let mut t := start
  for n in [1, 2, 3] do
    let state := stateAt (Federation.run cfg t) n
    let some c := Candidate.find state id | throw (IO.userError "missing candidate")
    let view := { env.preflight with preWitness := some ⟨c.gen, c.checked, env.preflight.stamp⟩ }
    let mode := if n == 1 then PartialMode.localWitness else .publicTransport 1
    t := t ++ [.attempt n { env with preflight := view } (.authorizePartial id mode)]
    if n != 1 then
      let j := (stateAt (Federation.run cfg t) n).effectJournal
      let some q := j.queue.head? | throw (IO.userError "missing partial")
      t := t ++ [.attempt n env (.dispatchPartial q.id)]
  for n in [3, 2] do
    t ← deliver cfg t n 1 env true
  let w := Federation.run cfg t
  let s := stateAt w
  let some c := Candidate.find s id | throw (IO.userError "missing quorum candidate")
  let some fin := s.finalize (node ⟨⟨1,11⟩, by simp [members]⟩ swap) c | throw (IO.userError "missing quorum")
  let view := { env.preflight with
    result := .broadcast,
    finalEvidence := some ⟨env.preflight.stamp, fin, 50, true, true, false, true⟩ }
  let e := { env with preflight := view }
  t := t ++ [.attempt 1 e (.proposeAssemble id)]
  let effect := (stateAt (Federation.run cfg t)).effectJournal.cursor
  t := t ++ [.attempt 1 e (.handoffEffect effect)]
  let result := Federation.run cfg t
  let tx := if swap then first.escape.tx else first.hot.tx
  let digest := bip143SigningMessage tx (input 10) 0
  check (if swap then "Escape sweep" else "Normal Hot handoff")
    (result.handoffs == [(1, fin)] && fin.member.tx == tx &&
      [11,12,13].all (fun k => result.exposedAuthority.contains ⟨digest, 0, k⟩))
  return t

def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected number")
  return n

def replay (file : String) : IO Unit := do
  let lines := ((← IO.FS.readFile file).trimAscii.toString.splitOn "\n").map (·.splitOn " ")
  let [["stage", w, m], a, b, c, d, e, f, ["partition", x, y], ["hot", hw, hm, expected],
      ["settle", sw, sm], ["rollback", rw, rm], ["retry", tw, tm], ["escape", ew, em]] := lines
    | throw (IO.userError "invalid schedule")
  let env := sample (← nat w) (← nat m)
  let mut t := members.flatMap (fun n => submitSpend n.node env first)
  for edge in [a,b,c,d,e,f] do
    let ["relay", src, dst] := edge | throw (IO.userError "expected relay")
    t ← deliver (group false) t (← nat src) (← nat dst) (sample 105 10) false
  t := t ++ [.extract 14, .extract 15, .attempt 1 (sample 106 11) .pending,
    .attempt 2 (timeEnv 107 12 {}) .prunePass, .attempt 3 (sample 108 13) .health]
  let ordinary := Federation.run (group false) t
  let alarm := Federation.run (group true) t
  let isolated := [← nat x, ← nat y]
  check "partitioned pre-horizon silence"
    (!alarm.crossedCutoff && !ordinary.crossedCutoff && alarm.observations == ordinary.observations &&
     alarm.extractedKeys == [14,15] && (stateAt alarm).armed && !(stateAt ordinary).armed &&
     isolated.all (fun n => alarm.inTransit.any (·.recipient == n) && !(stateAt alarm n).armed))
  let tx := first.hot.tx
  let digest := bip143Digest tx (input 10) 0
  check "P2WSH signing bytes and dust"
    (Verifier.hexEncode (BtcCodec.toByteArray digest) == expected &&
     BtcCodec.dustThreshold vault == 330 && tx.outputs.all (fun o => BtcCodec.aboveDust 3000 (codecOutput o)) &&
     digest != bip143Digest { tx with outputs := [out (pay 4) 600, out vault 350] } (input 10) 0 &&
     digest != bip143Digest tx { input 10 with amount := 999 } 0 &&
     digest != bip143Digest tx { input 10 with witnessScript := [81] } 0)
  let hot ← send false t (← nat hw) (← nat hm)
  let settled := hot ++ [.attempt 1 (sample (← nat sw) (← nat sm)) (.observeSettlement ⟨tx, 1, true, false⟩)]
  let beforeRollback := Federation.run (group false) settled
  let held := stateAt beforeRollback 4
  check "confirmed Hot spend with an unexposed reservation on the island"
    ((Candidate.find (stateAt beforeRollback) (hotId first)).any (·.terminal) &&
      ledgerCharge held.hotLedger == 650 && held.hotLedger.all (!·.exposed))
  let view := { chain with stamp := 2, removedAnchors := [1], tipMtp := some 70, prevouts := [] }
  let rollback := timeEnv (← nat rw) (← nat rm) view
  let rolled := settled ++ [.attempt 1 rollback .prunePass, .attempt 4 rollback .prunePass]
  let afterRollback := Federation.run (group false) rolled
  let state := stateAt afterRollback
  check "expired candidate evicted with exposed charge"
    ((Candidate.find state (hotId first)).isNone && ledgerCharge state.hotLedger == 650 &&
      state.hotLedger.any (·.exposed))
  check "expired unexposed reservation refunded"
    ((stateAt afterRollback 4).hotLedger.isEmpty)
  let retry := rolled ++ submitSpend 1 (sample (← nat tw) (← nat tm)) (spendPair 20 9 202)
  let denied := Federation.run (group false) retry
  check "velocity refusal after rollback" (lastBody denied == some (.reply (.refused (Refusal.hotVelocity.signView))) &&
    denied.exposedAuthority == (Federation.run (group false) hot).exposedAuthority)
  let cutoff := sample (← nat ew) (← nat em)
  let _ ← send true (t ++ [.attempt 1 cutoff .deadlineTick]) cutoff.rawWall cutoff.nowMono

end Replay

def main : IO Unit := do
  Replay.replay "tests/traces/federation.txt"
  Replay.check "codec golden vectors" ((← BtcCodec.Vectors.verify) ==
    (← IO.FS.readFile "packages/btc-codec-lean/vectors/golden-vectors.json"))
