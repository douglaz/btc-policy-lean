# Security policy

## Status and scope of evidence

This is experimental, pre-mainnet software. **Do not use it with real mainnet funds.** It has
had no external security audit and no mainnet production rollout.

What has been checked, by this project's own work:

- **Formal core.** Lean 4 proofs in `S25Proofs` about the executable core `S25Core`, replayed
  in the Lean kernel with `leanchecker --fresh`. They hold for that model under the premises
  stated beside each theorem.
- **Regtest federation.** Five-node 3-of-5 runs of the installed programs against Bitcoin Core
  regtest, with Recovery, crash, outage and partition faults.
- **F22 timing and wire audit.** Paired Normal and Duress runs that compare message lengths and
  latency before the Duress deadline. This is a measurement of one profile, not a proof.
- **Five-VM drills.** The operator flows and faults on five guardian virtual machines under KVM,
  on one physical host.

None of this replaces an independent audit or shows how the software behaves in production.

## Reporting a vulnerability

Report it privately through GitHub:
<https://github.com/douglaz/btc-policy-lean/security/advisories/new>

Do not open a public issue, pull request or discussion for an unpatched vulnerability. Include:

- the full commit ID you tested, and your platform if it matters;
- the component: verifier, node, operator kit, formal core or native shim;
- the steps to reproduce it, with a regtest example where possible;
- the impact: what an attacker gains, and what access they need first.

Use throwaway regtest keys and PINs in a report. Never send a real key, PIN or credential.

There is no stable release yet. Check a problem against the latest commit on `main` if you can.

## Trust boundaries and non-goals

- [Trust boundary](docs/trust-boundary.md): what each program checks, what it relies on and what
  is outside the assessment.
- [Operator guide](docs/operator-guide.md): who holds which secret, the host requirements, and
  the mainnet refusals in [section 11](docs/operator-guide.md#11-mainnet).
- [F22 empirical report](docs/f22-empirical-report.md): the Normal and Duress measurements, their
  sensitivity and their limits.

A limit those pages already state is known. A way past a guarantee they do claim is a
vulnerability: please report it.
