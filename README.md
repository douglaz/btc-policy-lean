# btc-policy-lean: a Bitcoin policy soft vault in Lean 4

A policy soft vault is a Bitcoin wallet whose everyday spends need two things: the user's key,
and signatures from `t` of `n` independent guardians that enforce the vault's policy (3-of-5 by
default). Guardians accept a spend only to an allowlisted destination and within the amount
caps, then hold it for a delay during which the owner can freeze it. The duress protocol is
designed to give the same answers for the Duress and Normal PINs until a deadline. At that
deadline, armed guardians enter Lockdown and authorize only the pre-signed Escape to a separate
escape wallet. A sufficiently large group of armed guardians can block spends they have yet to
sign. [Formal core](docs/formal-core.md) states the conditions. If the guardians are gone, two of
three cold keys recover the coins after a timelock.

Each guardian makes its own 256-bit signing key in memory and never writes the key or its PINs to
a file, so a guardian that stops is lost for good. A 3-of-5 vault survives losing two. The vault
is a standard P2WSH script on Bitcoin L1 and needs no consensus change. The protocol is defined
by [btc-policy-spec](https://github.com/douglaz/btc-policy-spec). This repository implements
Protocol v2, schema revision 5, and is checked against that specification at commit
[`70ce6fa`](https://github.com/douglaz/btc-policy-spec/tree/70ce6fa5a927a4f05b328646af5bedc0f8cd76e1).

## Status

> **Experimental, pre-mainnet software. Do not use it with real mainnet funds.** It has had no
> external security audit.

What this project has checked itself:

- **Proofs:** Lean 4 proofs about the executable core, replayed in the Lean kernel.
- **Programs:** test suites with planted faults that the gate must catch, for the verifier, the
  operator kit and the guardian node over mutually authenticated TLS 1.3.
- **Federation:** 3-of-5 regtest runs with crashes, outages, partitions and cold Recovery, and
  the same programs on five KVM virtual machines on one host.
- **Duress:** paired Normal and Duress runs that compare message lengths and latency. This is a
  measurement, not a proof.

A guardian refuses `network = "bitcoin"` unless it is told explicitly that this is an approved
pilot. [SECURITY.md](SECURITY.md) has the scope of the evidence, and the
[trust boundary](docs/trust-boundary.md) says what the programs rely on.

## What this repository builds

| Target | What it is |
| --- | --- |
| `btc-policy-verify` | Offline verifier: checks the public manifest and descriptor of a sealed set, and its wallet policy file if there is one, and validates signing requests against them |
| `btc-policy-node` | One guardian of the federation, from pairing to the end of its process |
| `btc-policy-operator` | The operator's kit: setup, deposit address, balance, spends, Refresh, freeze, status, watch, escape wallet, cold Recovery, backup check, retirement plan and rotation. A vault can be [made for hardware signers](docs/operator-guide.md#signing-with-a-device) |
| `S25Core`, `S25Proofs`, `S25Exhibits` | The executable state machine the node runs, the proofs about it, and deterministic examples |

Production code is Lean 4 plus a C shim in `c/` over libsecp256k1 and, for the node and the
operator kit, OpenSSL; the Python in `tests/`, `tools/` and `deploy/pilot/` is only test
harnesses, verification gates and the KVM pilot kit.

## Quick start

You need x86-64 Linux and Nix with flakes enabled. The flake pins every dependency.

```sh
git clone https://github.com/douglaz/btc-policy-lean.git
cd btc-policy-lean
nix develop --no-update-lock-file
```

Inside that shell, build the three programs and verify a sample sealed vault from the test fixtures.
The verifier prints a JSON report and exits 0.

```sh
lake build btc-policy-verify btc-policy-node btc-policy-operator
.lake/build/bin/btc-policy-verify verify tests/reader_sets/good-regtest
```

Build the proofs and replay them in the Lean kernel:

```sh
lake build S25Core S25Proofs S25Exhibits
lake env leanchecker --fresh S25Exhibits
```

Start the guardians on their own hosts, then run `btc-policy-operator setup` at the coordinator.
Compare the guardians’ check codes before entering the PINs. Try a whole vault on regtest with the
[one-machine rehearsal](docs/operator-guide.md#13-rehearsal-on-one-machine). To install one exact
revision, follow [Build and run](docs/cli-reference.md#build-and-run). To check a change, run the
[local gate](docs/local-gate.md).

## Documentation

| Document | Read it for |
| --- | --- |
| [Operator guide](docs/operator-guide.md) | Running a vault, one flow at a time |
| [CLI reference](docs/cli-reference.md) | Node, operator and verifier commands, configuration, exit codes and the report format |
| [Node reference](docs/node.md) | Routes, clocks, state, and what the tests do not cover |
| [Validator reference](docs/validator.md) | Signing request grammar, checks and exact refusals |
| [Formal core](docs/formal-core.md) | The six laws, the guarantees under coercion, kernel replay and the axiom policy |
| [Trust boundary](docs/trust-boundary.md) | What is checked, what is trusted and what is out of scope |
| [F22 empirical report](docs/f22-empirical-report.md) | The Normal and Duress measurements and their limits |
| [Local gate](docs/local-gate.md) | Quick and full gates, planted controls and live regtest suites |
| [Pilot kit](deploy/pilot/README.md) | Five guardian VMs under KVM, on regtest or public signet |
| [Security policy](SECURITY.md) | Evidence scope and private vulnerability reports |
| [Regtest federation](docs/regtest-federation.md) | The five-node runs, on loopback and over TLS between network namespaces |
| [TLS wire profiles](docs/f74-wire-profiles.md) | TLS parameters, certificates and who each route serves |
| [Libraries](docs/libraries.md) | Every dependency, its role and the test oracles |
| [Pilot report template](docs/pilot-signet-report.md) | What a public signet run records |
| [Third public signet run, January 2027](docs/pilot-signet-2027-01-01.md) | The eleven mixed Rust and Lean drills on one set of builds and a one-day soak, with the setup that still used files |
| [Second public signet run, December 2026](docs/pilot-signet-2026-12-26.md) | The eleven mixed Rust and Lean drills across two sets of builds, a one-day soak, and the open defects of the Rust guardian |
| [First public signet run, December 2026](docs/pilot-signet-2026-12-23.md) | Results and measurement limits for the eleven mixed Rust and Lean drills |

Three conformance records map the specification's requirements to evidence. A row marked partial
names what is missing.

- [Node record](conformance/minimal-node.yml)
- [Validator record](conformance/transaction-group-validator.yml)
- [Ceremony record](conformance/offline-ceremony-verifier.yml)

## License

Licensed under either of

- the MIT license ([LICENSE-MIT](LICENSE-MIT)), or
- the Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)),

at your option (`MIT OR Apache-2.0`).
