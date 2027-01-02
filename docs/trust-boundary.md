# Trust boundary

`Verifier.readArtifacts` reads a caller-supplied artifact directory and checks all nine
OPR-13 conditions. Success establishes mutual consistency of the five files and a valid
endorsement under every node signing key in the supplied descriptor. To establish that
these files belong to the intended ceremony, the operator needs the trusted descriptor
or wallet ID from that ceremony.

`Verifier.verifyArtifacts`, which `btc-policy-verify verify` and `setup` run, also checks `wallet-policy.json` when
the folder holds one. Each key in it must be admitted under MAN-47 and derive, through `/0/0`, the
descriptor's key at the same place, and the whole text must be the one the ceremony writes for those keys. The independence
comparisons then cover the parents, their `/0` children and the master fingerprints. The file's own origin of a
person's key proves nothing about the device: only its fingerprint's repetition is judged.
`backup-index.json` must name the file exactly when the folder holds it: a file without an entry, an entry without the file
and an index that cannot be read are refused. A folder without an index counts as one that names nothing, and a folder
that lost the file and its entry passes, because nothing signed names the file. Every other name in the index and every hash are for
`backup verify`. The guardians never receive the file, and no command that sends a request depends on it.

## LiveVault

The returned `LiveVault` contains the OPR-15 values reported by the executable, including
the authenticated message bound checked against the platform size type. It carries no
credential, endorsement bytes, or source manifest. Supply public data to the SHA-256 routines.

## JSON profile and byte limits

The reader follows symlinks and checks that each named path resolves to a regular file
before opening it. It reads `manifest.json` first and checks the revision before decoding
the current schema or opening any sibling. It opens the named paths directly, with no
directory enumeration or network access.

| File | Reader limit in bytes |
|---|---:|
| `manifest.json` | 131,072 |
| `descriptor.txt`, and `backup-index.json` and `wallet-policy.json` when `verify` finds them | 16,384 each |
| `wallet-id.txt`, `manifest-hash.txt`, `coordinator-auth.pubkey` | 256 each |

These limits apply to the file bytes before UTF-8 decoding and trimming ASCII space, tab,
carriage return, line feed, vertical tab and form feed. They are independent of the
manifest's `max_msg_bytes`. The handle read requests at most the file's limit plus one byte.
The regular-file check and the open are separate operations. A concurrent change to the
path can make the offline run hang or read different bytes. Conditions (1), (3), (6) and
(8) then check the bytes it reads against the manifest and the recomputed digests.

The revision scan validates JSON syntax, retaining just the top-level `protocol_version`.
The current-schema pass rejects duplicate decoded member names, fractions, exponents,
negative zero, integers outside ±(2⁵³ − 1) and lone UTF-16 surrogate escapes. Both passes reject
leading zeros, trailing data and values more than 64 levels below the root.
The schema requires the WIR-12 member names and types at both object levels.

`btc-policy-operator recover` reads a revision-5 set sealed before the integer, depth and descriptor
backup limits existed, or before a channel key that two guardians share was refused. It retains the
earlier 64-bit integer and descriptor parsers, reads `descriptor-backup.json` without the new byte
limit and does not compare the guardians' channel keys. `balance --backup` reads that file the same way. Every
other command, `balance --sealed` included, refuses such integers, descriptors and channel keys, and refuses the
larger backup file where it reads it. `balance --sealed` does not read it.

The byte conversion checks bounds before narrowing and has a preservation proof.
The manifest and endorsement preimages use local revision-5 encoders, checked against an
independent Python encoder and a fixed manifest-hash vector. The gate checks
declaration dependencies and compiler attributes, then replays the declarations in a fresh
Lean kernel environment.
The one compiled override it accepts is the constructor number that Lean itself writes for an
inductive type, and it reads both bodies to tell.

The `Verifier.Secp` boundary takes public bytes and returns typed results. Its
four foreign declarations call the small C shim. The shim uses libsecp256k1's
restricted static context, with one library self-test before first use. It checks
compressed points and strict DER, rejects high-S signatures and verifies the original
signature against a 32-byte digest.
It checks lengths before passing bytes to the library. The gate allowlists just
those foreign declarations and their C symbols. Kernel replay checks the Lean
declarations. The vector and artifact executables exercise the linked C path.

`verifier_secp_tweak_add` reuses the static context and compressed point parser.
It checks a 33-byte input point, its 02 or 03 prefix and curve membership, and a
32-byte big-endian tweak. It calls `secp256k1_ec_pubkey_tweak_add` and then
`secp256k1_ec_pubkey_serialize` in compressed mode. Success requires exactly 33 output
bytes. The Lean wrapper returns `Except Secp.TweakError ByteArray`.

| Status | Meaning |
| --- | --- |
| Success | The returned byte array contains the 33-byte compressed child |
| 1 | Wrong input point length |
| 2 | Wrong input point prefix |
| 3 | Input point fails curve parsing |
| 10 | Static context initialization failed |
| 11 | Wrong tweak length |
| 12 | Tweak is at least the curve order or the result is at infinity |
| 13 | Compressed serialization failed or reported an unexpected length |

Lean maps status 12 to `notDerivable` and the other failures to typed shim errors.
The three other C entry points return these statuses.

| Entry point | Success | Refusals |
| --- | --- | --- |
| `verifier_secp_check_point` | 0, valid compressed curve point | 1 wrong length, 2 wrong prefix, 3 curve parse failure, 10 context failure |
| `verifier_secp_check_signature` | 0, admitted DER encoding and scalars | 4 signature too long, 5 invalid DER, 6 high S, 9 invalid scalar, 10 context failure |
| `verifier_secp_verify` | 0, valid ECDSA signature for the public point and supplied digest | All point and signature refusals above, 7 wrong digest width, 8 verification failure |

The Lean wrappers map unexpected status values to typed foreign failures. The
shim links libsecp256k1 0.8.0 from the pinned Nixpkgs. SHA-256, SHA-512,
HMAC-SHA512, RIPEMD-160, HASH160 and the surrounding BIP32 derivation logic are Lean
code. The gate compares the hashes with published SHA-512, RFC 4231 and RIPEMD-160
vectors, and uses independent Python and PyCryptodome digests for generated padding
and HASH160 cases. An extended public key carries
its compressed point, network flavour, chain code, depth, parent fingerprint and
child number. `derivePath` advances the key and chain code at every fixed step.
Reuse its result with `deriveChild` for each variable index. Each eligible child
costs one HMAC-SHA512, one tweak-add and one HASH160 for its parent fingerprint.
Hardened indices return `notDerivable` before hashing or calling the shim.
Malformed chain code length and depth overflow have their own errors.

The shim performs no I/O. The reader checks the curve point of each admitted descriptor
key, including the public point inside a BIP32 extended key. It compares the coordinator
and node keys to their bound values and recognizes numeric socket addresses as text.
The final endorsement check uses the recomputed wallet ID and manifest digest and the
descriptor's node keys in canonical order. It refuses high-S and verifies the original
DER signature over the tagged MAN-6 preimage, including each ordered endpoint string.

The executable trusts the pinned libsecp256k1 implementation and the shim, the Lean
compiler and runtime, and the native C compiler, linker and operating system. The hashes
and signature checks rely on the SHA-256 and secp256k1 ECDSA security assumptions. The Lean
hash implementation is trusted on the evidence of published vectors, the implementation-
diverse fixture generator and the gate's negative controls. Kernel replay checks the
proofs and declarations. Native execution and the operating system boundary are exercised
by the build, binary tests and syscall trace.

## Native argument boundary

On Linux, Lean converts the OS arguments to strings before calling the verifier. With
U+FFFD in an argument, the executable reads `/proc/self/cmdline` and requires the original
argument bytes, after the program name, to equal the valid UTF-8 encodings of the same
arguments. An unreadable or different raw vector is a usage refusal. A legitimate
U+FFFD path is usable with readable procfs. The system loader loads the shared libraries
before the executable runs. The exact help invocation skips the raw argument check and
accesses no artifact paths.

## Reader refusals

The first stderr line of a `verify` refusal is a reader code. The second line is
`The public ceremony artifacts could not be verified.` Validation prepends
`vault:` to the reader code and keeps the same second line.

| Code or prefix | Meaning |
| --- | --- |
| `artifact:<filename>:<reason>` | Missing, inaccessible, non-regular, oversized or invalid UTF-8 artifact |
| `json:<reason>`, `revision:<reason>`, `schema:<reason>` | Manifest syntax, protocol revision or field profile |
| `descriptor:<reason>`, `descriptor-mismatch`, `template:<reason>` | Unsupported, inconsistent or invalid vault descriptor |
| `wallet-id-mismatch`, `template-claims-mismatch` | Wallet or template claims disagree with the recomputed values |
| `network:expected-bitcoin-signet-regtest` | Network outside the supported set |
| `destination:<role>:<reason>`, `allowlist-order` | Destination descriptor, key flavour or canonical ordering |
| `coordinator-point`, `coordinator-mismatch` | Coordinator public key invalid or inconsistent |
| `node-id:<i>`, `node-signing-key:<i>`, `node-endpoint:<i>`, `node-channel-point:<i>`, `channel-coordinator:<i>`, `channel-repeated:<i>` | Node binding or channel field invalid, or a channel key that the coordinator or an earlier node has too |
| `manifest-widths`, `manifest-hash-mismatch`, `max-msg-bytes-width` | Manifest integer width or recomputed hash |
| `endorsement:<reason>:<i>` | Node endorsement encoding, preimage or signature refusal |

Node indices begin at zero. The [reader case inventory](../tests/reader_sets/cases.json)
lists concrete reasons and the [typed code renderer](../Verifier/Reader.lean)
defines the full reader alphabet.

## Request validation

The validator obtains the sealed vault through the same five-file reader before reading
the request. These are its only input files. Validation opens no key or secret file
and uses no network. Acceptance means that the Refresh or Spend group is consistent with
that sealed vault and the display gives each member's exact fee, outflow and outputs. The
result carries no signature or authorization and supplies no proof that the coordinator is
honest. Each input's amount and script come from its full previous transaction, which
hashes to the input's txid; the witness UTXO must agree with it. The validator checks neither chain state nor whether those outputs exist or are
unspent. Relay, node policy after ingress, node decoding and envelope bounds, and prevout
grounding against Bitcoin Core are outside the validator.

The transaction parser checks minimal lengths and derives transaction IDs from stripped
serialization. The display and BIP143 digests use the same transaction and witness UTXO
amounts, and the digests bind the whole sealed witness script. Only the display reaches
stdout.

The request's wallet ID and PSBT derivation hints carry no authority. The four commands that write PSBTs add
the hints of a checked `wallet-policy.json` for hardware signers (OPR-94), and no check reads them back. Ownership comes
from the fixed vault descriptor. The first output outside the vault, escape descriptor
and hot allowlist determines the stage-2 destination refusal. Its own hint selects
`CHANGE_NOT_DERIVABLE:verified_change` when present or
`DEST_NOT_ALLOWED:destination_allowlist` otherwise. The file limit applies to the UTF-8 JSON
bytes, including base64. The regular-file check follows symlinks. A concurrent rename between
metadata inspection and open can change which file is opened, as with the artifact reader.

After the destination check, the stage-2 `PSBT_INCONSISTENT:transaction_class`
refusal covers mixed admitted destinations and excess vault outputs. The stage-3 code is
`stage-3:refresh:PSBT_INCONSISTENT:transaction_class` for a classified non-Refresh member
of a Refresh request. Each has a distinct typed rule and explanation. The library computes
BIP143 digests for every input of an accepted group, in member order and then input order.

For Spend, the validator completes the primary transaction, then the single Escape. Each
member goes through base64, PSBT and transaction parsing, the witness-UTXO checks, policy
evaluation and classification in that order. Policy runs PSBT consistency, ownership,
destinations, the sealed per-transaction hot budget, then the fixed 10% fee cap. Equality
passes both amount limits. The Escape also runs the hot budget check before its class is
required to be escape.

The validator reference gives the exact codes, member prefixes, check order and stderr wording.
[Refusal reference](validator.md#refusals-and-exits)

### Coordinator trust

SIGHASH_ALL authenticates the transaction bytes and carries no role. A hostile coordinator
can resubmit a transaction it obtained earlier under another request. Revision 5 offers one
Escape per Spend, so no fee ceiling applies offline. The node-side bounds are the 10% fee
cap at ingress and the fire-time coverage check of the whole vault before an Escape leaves.

Alerts are pulled by the coordinator, and no guardian sends one. A hostile coordinator can suppress them all. That is
accepted for a coerced operator, who knows it already. It is a real limit for stolen recovery keys, which give no other sign.
An alert is the word of a guardian: one hostile guardian can invent a spend or withhold it, and `btc-policy-operator watch`
says how many report the same one. No alert proves a spend. The operator's own Bitcoin Core does.

The watch file beside the authorization record holds hashes and one number for each guardian, its alert cursor. A guardian
that received a PIN can write the PIN into that number. The file is readable by its owner alone, no output prints the
number, and the operator deletes the file when the vault is retired.

## Descriptor coverage

The MAN-39 subset admits compressed public keys and public extended keys. Origin
fingerprints and numeric origin paths are supported. Extended keys may have numeric
suffix paths, at most one numeric multipath tuple and a final wildcard. Rendering preserves
key and child order, lowercases hex and fragment names, removes leading zeros from
numbers and normalizes the supported hardened spellings. Tuple alternatives must be
distinct, and all tuples in one descriptor must have the same number of alternatives.

The output forms are bare `pk`, `pkh`, `multi` and `sortedmulti`, `wpkh`, `sh(wpkh(...))`,
`wsh`, `sh(wsh(...))`, `sh(sortedmulti(...))` and `tr`. Bare multisig admits up to three keys,
`sh(sortedmulti(...))` up to 15, and witness-script multisig up to 20. A witness script is a
top-level `sortedmulti` or Miniscript with every fragment, wrapper and alias that MAN-39 names, and
a `tr` leaf is the same with `multi_a` in place of `multi`. The reader checks Miniscript's correctness
type and refuses a height- and a time-based lock of one kind on one way to spend. It checks neither
malleability nor Bitcoin's limits on a script, and it admits a repeated key. The keys of a `tr` are
written compressed or extended, and only their x coordinate counts. A descriptor is at
most 32 expressions deep, counted on its canonical rendering from the outer function to the deepest
leaf: each function, fragment, wrapper letter and brace pair counts one, and keys, numbers and hashes none. Descriptor bodies contain no whitespace.

Any supplied checksum is checked over the input body before normalization. The vault
sidecar may omit it. Destination descriptors must include it and exactly match their
canonical rendering. Condition (1) rejects vault-side suffix derivation paths and
wildcards before the CHN-8 derivation-path refusal can apply. Condition (2) then excludes
origins and extended keys from the vault template. See the OVR-17 record for forms
outside this subset and the remaining conformance gaps.

## The escape wallet on mainnet

On `bitcoin` the shared validator refuses an escape wallet that one cosigner alone can spend, or that can be
spent without a relative lock of fourteen days (MAN-51). It reads public text: it takes every hash as known and every
absolute time as past, and counts two key expressions as two cosigners. It sees nothing of who holds a key or
where. Lean proves that an answer of no to the first question leaves no single cosigner that opens the
descriptor under the reading, and a table of cases is the evidence that the reading is the specification's. Recovery does
not run the check.

## Destination lookup cost

Each descriptor expands in lockstep over its multipath tuples. A definite path builds
index zero once. A ranged path derives each key's fixed prefix once and steps through
the inclusive sealed index bound until it matches the queried script. The cache holds
one cursor and a set of derived scripts per visited path for the life of the request.
Additional outputs reuse those scripts and resume from the cursor. The escape descriptor
is checked before the hot descriptors. The evaluator receives definite witnesses to
the matched scripts, so its index lists stay small.

Hardened wildcard paths and branches with hardened fixed steps have no usable scripts.
Indices with the BIP32 hardened bit set require no child work. An unusable tweak skips
that index. Decode, shim and serialization failures refuse with `destination-script`
and a typed library reason. The scan accepts the whole sealed 32-bit range. Time and
cache space grow with the number of visited indices and derivable scripts. A ranged
key requires one HMAC-SHA512, one public point tweak and a parent fingerprint per
index. A multisig path pays the key cost for each ranged key, plus script construction
and any output hashes.

One Linux x86-64 run under the earlier revision matched a single-key `wpkh` escape output at
index 10,000 in 0.469 seconds across 10,001 indices. That is about 47 microseconds per index,
including process startup and artifact verification. Scan time depends on
descriptor shape, the sealed bound, the queried scripts and machine load.

## Revision-5 node

The live node crosses the clock, socket and chain-backend boundaries. A guardian draws its
parent secret into locked memory, derives its signing and channel keys there and holds its
two PIN slots in locked memory. Protect its memory against hibernation, snapshots and
cloning. The guardian writes no file.

Setup uses TLS 1.3 on the guardian's own listener. The coordinator pins the TLS identity in
the pairing code, and the guardian binds to the coordinator auth key that proves the code's
secret and its setup certificate. Only that key may configure and start the guardian. The
human comparison before PIN entry guards against a substituted pairing code. The trusted
coordinator sees both PINs during setup and can substitute them if compromised. Cleaning
the coordinator afterwards cannot recover their secrecy.

The same process switches permanently to the vault API after it accepts the prepared
attempt. Its signing, channel and PIN state and Lockdown publication live until it stops.
It relies on Linux process hardening and memory locking, the pinned Lean runtime,
libsecp256k1 and OpenSSL. The node checks transaction identity, ancestry, linkage, merkle
roots and snapshot consistency where it uses Bitcoin Core's RPC view. Regtest validates
the final consensus witness and supplies mempool policy for the exercised transactions.

The coordinator signature and manifest-pinned peer keys authenticate input. A peer partial
can add a verified witness to an existing candidate. New signatures require the local
ingress and release gates. The node-only native object owns the locked signing keys and the
isolated signature stack. Signing and verification of PIN-bearing preimages take that path.
Receive chunks, header and body arrays, parsed PIN bytes, hash state, channel envelope
fields and relay payloads are scoped and wiped, and byte checks read
them in place rather than through a boxed copy. The Lean runtime moves a short read out of
the buffer it was received in, so the shim wipes that buffer before the runtime frees it.
A wipe writes the array in place, so every other holder of it sees zeros. The shim cannot tell a
harmful holder from the frame, promise or write queue that often keeps one, and does not refuse
them. It refuses to load a key from bytes that something else holds. It writes nothing over a
constant of the program and reports the first such wipe on standard error; the guardian goes on. The
gate and the live suites refuse a node that prints that line.
The runtime tests use generated markers and
inspect backed writable mappings after selected ends of ownership. A header or body read keeps
ownership of an incomplete local request for at most five seconds.

### TLS boundary

Under a routable manifest every connection to a node runs TLS 1.3. The node relies on
OpenSSL for the handshake, the record protection, its Ed25519 TLS key and the parsing of a
caller's certificate. Any host that can reach a pinned endpoint can make the node run a
handshake and parse a certificate before the node knows who it is. Such a connection holds one of
the listener's 128 places until its deadline, five seconds from its arrival for the handshake and the
request header together. Of the 128, 32 are kept for the addresses the manifest pins for the other
members, an equal part for each, so a stranger can fill 96. It then keeps out the coordinator and any
member that dials from an address the manifest does not pin for it. A host that can connect from a
member's address can fill that member's part, and a false DNS answer for a member's host name moves that
part elsewhere. Neither gives any authority: the handshake alone names the caller.

OpenSSL does not decide who a peer is. Its chain validation is replaced by one check: the
certificate's Ed25519 key must be signed, in the certificate's one extension, by a secp256k1
key the manifest seals, over the manifest hash and that TLS key. libsecp256k1 verifies that
signature. No certificate authority, trust store, host name, DNS answer, validity period or
revocation list takes part. A certificate bound to a member's channel key is that member on
`/channel`. One bound to the coordinator auth key is the coordinator on `/sign` and the read
routes. Any other certificate, or none, is nobody.
[F74 wire profiles](f74-wire-profiles.md)

TLS adds three things to the loopback profile. Carriers, which hold PINs, and every other
request and reply are encrypted between hosts. A caller that holds no sealed key is turned
away before the node reads a body. A node writes a Carrier or a partial only to an endpoint
that proved the channel key sealed for it. TLS replaces nothing: a `/channel` envelope still
needs its sender's signature, and the sender it names must be the member the certificate is
bound to. A `/sign` request still needs the coordinator's signature. A member's certificate
cannot stand in for another member or for the coordinator.

The TLS key is created per process and held by OpenSSL, outside the node's locked
allocations. A binding has no expiry and cannot be revoked. A copied TLS key with its
certificate lets its holder complete handshakes as that member or coordinator until the
manifest is replaced. With a member's, the holder is served on `/channel`, where every
envelope still needs that member's channel signature, and a holder that can also intercept
the member's address receives the Carriers and partials sent to it. With the coordinator's,
the holder reads the three read routes and is served on `/sign`, where every request still
needs the coordinator's signature.

The read credential provisioned by setup when `read_auth = true` is a bearer secret. Whoever holds it reads `/pending`,
`/events` and `/healthz` of that node and can do nothing else. The guardian holds it in memory, and a reader sends it inside TLS on every read. The node does not learn
whether the reader checked the node's certificate first; a reader that skips that check can
hand the credential to an impostor. Preparation refuses a credential that repeats the
coordinator auth key, a PIN, a PIN slot verifier or the escape operator credential.

A remote escape wallet is pinned by the Ed25519 key of its certificate, not by a sealed key.
TLS keeps the exported parent and the session proofs from other hosts. The wallet is
authorized by the shared credential, as on loopback, and on a routable link it serves only a
node whose certificate is bound to a member's sealed channel key: no certificate, an unbound
one, a foreign binding and the coordinator's binding are refused before a request is read.

### Poison boundary

`poisonLatch` takes no lock. It publishes poison and Lockdown in one atomic guard word, then
aborts every registered outbound connection with `connect(AF_UNSPEC)`. Every authority-bearing write (a Carrier relay, a partial, a transaction handoff
to Bitcoin Core, an escape-operator export) uses a link from a fixed table of 64 slots. The
link enters its descriptor in the table before it reads the guard word, and both use
sequentially consistent C11 atomics. A write that reads poison sends nothing. A write that
read the word before poison is in the table when the abort scans it. So no byte of such a
write leaves the node after `poisonLatch` returns. Bytes the kernel sent before that point
may have reached the peer. A TLS link enters the table before its first handshake packet and
sends every record through the same descriptor, so the abort ends it in the same way. A full
table refuses the write with zero bytes. A poisoned node freezes its heartbeat beside
`locked_down: true` and answers 500 on `/pending` and `/channel`.

The trust claim is limited to the supported profile and recorded observations. The host
boot image, hibernation behavior, whole-runtime copy lifetime, public-network perimeter and
side-channel timing or resource properties remain outside the assessment. The routable form
has run between network namespaces and in [five KVM guests](../deploy/pilot/README.md) on one
physical host, including simulated delay and loss in the VM drills. The
[F22 empirical report](f22-empirical-report.md) measures Normal and Duress wire bytes and
latency before `T`. It is evidence for that profile, not a proof.
[Node reference](node.md) · [Conformance record](../conformance/minimal-node.yml)
