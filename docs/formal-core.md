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
  one (`holderDecisionArmsOnDuress`).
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
| `Law3` | For a spend with a non-escape destination, if no Normal opening covers any input's signing message and the signing-message premises below hold, the federation cannot reach a threshold of distinct signers on every input or hand off that spend. The signer count includes extracted keys |
| `Law4` | An Escape is handed off only for an eligible candidate the node holds, after the final checks, with the sealed coverage and a threshold of distinct signers on every input |
| `Law5` | If at least `q` honest guardians have charged each Hot spend in their windows, `q` times the total charge is at most the number of honest guardians times the window cap |
| `Law6` | A node authorizes only a member it had already accepted with a valid user signature, and hands it off with those user signatures unchanged |

`Law3` assumes a positive threshold, a nonempty input list and a shared signing-message
function that distinguishes transactions at each input index. A Normal opening is an accepted
Normal decision bound to a pair containing the newly opened Hot candidate. The Lean statements
give the full premises for all six laws.

## Replay and axiom policy

Build the libraries and replay them in the Lean kernel inside the development shell. The
exhibits import the other two libraries, so one fresh replay checks all three.

```sh
nix develop --no-update-lock-file
lake build S25Core S25Proofs S25Exhibits
lake env leanchecker --fresh S25Exhibits
```

`tools/s25_controls.py` audits every theorem of the three libraries and of
`Node/S25Agreement.lean`. A theorem may depend only on Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`. A declared axiom, `sorry` or `admit` in those sources
fails the audit. The same script plants faults in the core that the exhibits must catch. The
[full gate](local-gate.md#full-gate) runs the replays, the audit and the planted faults.
