# Formal core and proofs

`S25Core` defines the executable state transitions, `S25Proofs` proves the six system laws,
and `S25Exhibits` runs the deterministic witnesses. The installed node holds one `S25Core`
state per process and steps it through thin adapters for HTTP, the channel, clocks and
Bitcoin Core. `Node.S25Agreement` proves that those adapters agree with the core's steps and
projections. The full gate replays the libraries and the agreement in the Lean kernel and
checks the planted controls.

On top of the six laws the core proves three guarantees for an owner under coercion or with a
compromised guardian in the federation.

- **The freeze holds across the federation.** Take a set of guardians large enough that the
  rest are fewer than `t`, such as any `t` of `2t − 1`. Once they are armed, a Hot spend none
  of them had signed never collects `t` distinct signers, in whatever order messages arrive
  and whichever links are cut, and none of them hands it off (`duressFreezeBlocksQuorum`,
  `holderQuorumBlocks`). No other node hands it off either, given that every share a node
  stores was really signed (`duressFreezeBlocksHandoff`). A holder decision arms on the
  Duress PIN whether or not the request was accepted, and opens a pair only for an accepted
  one (`holderDecisionArmsOnDuress`). A receipt of a Carrier staged before Lockdown still
  counts after it (`S25.Exhibits.countsInLockdown`).
- **After Lockdown only the Escape leaves.** A locked-down node authorizes nothing but an
  Escape (`lockdownOnlyEscape`), and no relay or partial from a peer makes it drop a selected
  Escape while the step's clocks are inside the window of the deadline the node held
  (`peerCannotCloseEscapeWindow`).
- **Deadlines only tighten.** No step lowers the deadline ratchet or a high-water mark
  (`ratchetMonotone`). An armed deadline can be pulled earlier and never pushed past the
  present (`armedDeadlineNeverLater`). A Lockdown that is due stays due, and the next tick
  latches it under any wall clock (`dueStaysDue`, `dueTickLocks`). A registered candidate
  keeps its schedule, so no replay or relay shortens a Hold (`residentScheduleImmutable`,
  `holdNeverShortened`).

Their limits are stated next to the theorems. A share exposed before its guardian armed is
never revoked, so the freeze covers only what the blocking set had not already signed. The
core's signatures are abstract, so the handoff clause for nodes outside the blocking set takes
the unforgeability of stored shares as a premise. The
Escape window is measured against the deadline before the step: a due deadline can slide to
the present on a later acceptance. A wall clock rolled back before the ratchet or a tick has
reached the deadline is a clock fault the theorems do not cover. The theorems are about the
executable core under the premises they state, and `Node.S25Agreement` ties the installed
node to that core. Timing and resource side channels stay empirical.

The holder decision selects by arithmetic, so that both PINs cost the same work: it reads every
record of the spend, evaluates both sides of each choice, and has no branch on a Duress bit or
on the arm (`select`, `least`, `greatest`, `either`; `S25Proofs/Select.lean` shows that each is
the plain expression). `tools/s25_gate.py` reads this in the C that Lean writes and refuses every
branch that is not of a listed form. Nobody measured the running time, the machine code of that C,
or the multiplication's division.

The Hot caps count a spend's destination outputs plus its miner fee, per transaction and in
the rolling window. Each node keeps its own window, so the federation-wide bound is `h / q`
windows for `h` honest nodes and `q` honest signatures per spend: 5/3 of `hot_max_per_window`
for a clean 3-of-5, and three windows with two keys extracted (`law5HotCharge`,
`federationSpendBound`). [Hot caps](node.md#hot-caps)

## The six laws

`S25Proofs/Laws.lean` states the laws and `S25Proofs` proves them for every configuration and
every reachable state or schedule of the model. In short:

| Law | What it says |
| --- | --- |
| `Law1` | Two federations that differ only in which PIN is Normal and which is Duress give the same observations under every schedule, until either one crosses the cutoff |
| `Law2` | Lockdown, poison and the armed state are never undone. An armed node authorizes no Hot spend, and a poisoned node has no effects |
| `Law3` | For a spend with a non-escape destination, if no Normal opening covers any input's signing message and the signing-message premises below hold, the federation cannot reach a threshold of distinct signers on any input or hand off that spend. The signer count includes extracted keys |
| `Law4` | An Escape is handed off only for an eligible candidate the node holds, after the final checks, with the sealed coverage and a threshold of distinct signers on every input |
| `Law5` | If at least `q` honest guardians have charged each Hot spend in their windows, `q` times the total charge is at most the number of honest guardians times the window cap |
| `Law6` | A node authorizes only a member it had already accepted with a valid user signature, and hands it off with those user signatures unchanged |

`Law3` assumes a positive threshold, a nonempty input list and a shared signing-message
function that distinguishes transactions at each input index. A Normal opening is an accepted
Normal decision bound to a pair containing the newly opened Hot candidate, at a step that leaves the
node unarmed. An accepted holder decision can open the pair and arm the node in the same write.
That write supplies no Normal opening for `Law3`. The Lean statements
give the full premises for all six laws.

## The running node's transitions

The installed node does not run `Node.step` under one fixed configuration. It splits a request
into the seven steps of `S25Core.Node`, hands each call its own evidence in place of the four
oracles a worker answers (coordinator check, signature tag, Carrier hash and PIN verdict),
writes three results directly, and reads Lockdown and poison from its guard. `Reachable`
covers all of these: the full step and each split step under the sealed configuration with any
evidence (`NodeCall`), and each direct write (`NodeWrite`).

- Every call and every write keeps the ledger limit and the charge bound, only tightens the
  schedule and keeps the accepted history verified (`NodeInv`, `reachableMoveSafe`).
- `Law2`, `Law4` and `Law6` hold for every call under any evidence (`callLaw2`, `callLaw4`,
  `callLaw6`). So do the Lockdown and Escape-window guarantees (`callLockdownOnlyEscape`,
  `peerCallCannotCloseEscapeWindow`, `writeKeepsEscapeHeld`), and no run of calls and writes
  shortens a Hold (`holdNeverShortenedByMoves`). The Escape-window guarantee covers each call the
  runtime makes for a peer's message, also those that rule on a relayed Spend or Refresh and commit
  it (`NodeCall.peer`, `relayed_steps_are_peer_calls`).
- `Node.S25Agreement` shows that each step the runtime commits is one such call, that its
  direct writes are admissible, and that the state a transaction reads under the guard is
  reachable and keeps the invariants (`store_steps_are_calls`, `fence_writes_are_calls`,
  `runtime_reachable`, `runtime_invariants`, `runtime_call_safe`).

The set is wider than what the node does: a call takes any action, environment and evidence, and
the write that binds a ruling's intent takes any pair, Carrier hash and duress bit. That the node
writes its store through these adapters alone, each under its store locks, is read from
`Node/S25State.lean`, where the write is private. The guard's word is an atomic cell outside Lean.
The proofs take as a premise that it never lowers a latch, which its two Lean publications satisfy
(`guard_publications_grow`). `Law1`, `Law3`, `Law5` and the federation freeze are stated over
schedules of whole steps.

## Federation and Bitcoin signing

[`S25Proofs.Federation`](../S25Proofs/Federation.lean) specializes the threshold
invariant to P2WSH SIGHASH_ALL. For any external destination and one input with a
quorum of distinct counted signers, `federation_no_quorum_theft_under_reorg`
finds a member outside the final extracted set, its Normal opening and the scheduled
node attempt that emitted its authority for that transaction. The fee-inclusive
charge fits the transaction cap. Its active ledger fits the window cap at every
prefix, including under different chain views and delayed or undelivered frames.
This is a per-member rolling limit.

[`Bip143`](../S25Proofs/Bip143.lean) proves dust agreement, equality of the cached
verifier digest with the [codec](../packages/btc-codec-lean/README.md), and agreement
with the node's numeric signing message. The codec proves the SHA-256d width.
`bip143_preimage_binds_outflow_and_script` requires well-formed unsigned wire fields,
32-byte txids, a selected input matching its fact, and four pairwise collision
exclusions for prevouts, sequences, outputs and the final preimage. `SigningDomain`
compares the target with signing requests from the run. The proofs exhibit an
equal-message pair and [two distinct valid requests](../S25Proofs/Bip143Witness.lean)
satisfying the separation premises. The witness script supplies scriptCode directly.
Script execution, signature security and the truth of backend evidence remain
outside the proof.

[`Velocity`](../S25Proofs/Velocity.lean) compares budgets at one sample. Age uses
monotonic time and expiry uses the raw wall clock. The sample's wall time must be
at least the step's raw time. Expired unexposed reservations can be refunded.
Exposed charges stay active through the inclusive window boundary. Admission may
retain additional reservations. `reorg_never_amplifies_hot_velocity` covers
settlement, watch, pruning, partial receipt, release checks and deadline ticks.

`federation_silence_pre_horizon` preserves `FedCoupled` and equates newly appended
public observations for each common action while both sides stay below cutoff.
`federation_trace_silence` lifts this to schedules. The equality covers the complete
modeled observations. Network latency and physical side channels remain empirical.

## Replay and axiom policy

Build the libraries and replay them in the Lean kernel inside the development shell. The
exhibits import the other two libraries, so one fresh replay checks all three.

```sh
nix develop --no-update-lock-file
lake build S25Core S25Proofs S25Exhibits BtcCodec fed-trace-replay
lake env leanchecker --fresh S25Exhibits
lake env leanchecker --fresh Tests.FedTraceReplay
.lake/build/bin/fed-trace-replay
```

The [five-node schedule](../tests/traces/federation.txt) compresses the regtest
and day-window flows into synthetic inputs, reordered relays, a partition,
Hot and Escape handoffs, and a rollback followed by a refused retry. It checks
that eviction keeps the exposed charge and refunds an expired unexposed reservation.
It also checks the signing bytes and codec vectors. Signatures and backend responses
are fixtures.

`tools/s25_controls.py` and `tools/S25Audit.lean` audit the three libraries,
`Node/S25Agreement.lean`, the codec and the replay executable. A theorem may depend only on Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`. A declared axiom, `sorry` or `admit` in those sources
fails the audit.

`tools/Walk.lean` reads the same axioms from every declaration that the programs hold, and refuses a
value the kernel does not have: an `unsafe`, `partial` or `opaque` declaration, `implemented_by`, `extern`,
an `init` attribute, a `csimp` lemma, and a body that takes the name under which Lean compiles another
one. It refuses a handle of a native object whose type is not `opaque`, because Lean would choose the
form of its value and not count its references. The exceptions are the native functions it lists, the
bodies Lean itself writes, and two loops of the node that no theorem speaks of. The word `csimp` may
not stand in a walked source at all, because a local lemma leaves no record.

`tools/s25_controls.py` also plants faults in the core that the exhibits must catch. The
[full gate](local-gate.md#full-gate) runs the replays, the audit and the planted faults.
