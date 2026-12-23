# F74 wire profiles

The specification decides that a routable federation runs TLS 1.3 with both ends
authenticated, that non-loopback reads are authenticated, that an escape operator may be
remote and that each node reports its peer deliveries. It leaves the encodings open as `F74`.
This page states the encodings `btc-policy-node` uses. They are this implementation's
choices. No interoperation with another implementation is claimed for them until the
specification settles each one.

## Manifest forms

A manifest pins every endpoint in one of two forms (`MAN-4`). A manifest that mixes them, or
pins an endpoint in neither, is refused by `btc-policy-verify` (`node-endpoint:<i>`) and by
the node (exit 115 with the same reason).

| Form | Endpoint | Transport |
| --- | --- | --- |
| Loopback | `127.0.0.1:<port>` | Plaintext HTTP on one machine. No transport security is claimed. |
| Routable | `<host>:<port>` with one of the hosts below | TLS 1.3 on every connection to a node, as below. |

A routable host is one of three, each in the one text that reads back byte for byte
(`MAN-11`):

| Host | Text | Refused |
| --- | --- | --- |
| IPv4 literal | Four decimal octets with no leading zero. | `127.x.x.x` (but for the loopback form's `127.0.0.1`) and `0.0.0.0`. |
| IPv6 literal | In brackets, as RFC 5952 writes it: lowercase, no leading zeros, the longest run of two or more zero groups as `::` (the first on a tie), and an IPv4-mapped address as `::ffff:a.b.c.d`. | `::1`, `::`, `::ffff:127.x.x.x`, `::ffff:0.0.0.0`, a zone identifier, and any other spelling of an address. |
| Static host name | Lowercase RFC 1123 labels of 1 to 63 letters, digits and inner hyphens, joined by dots, 253 characters at most, with no trailing dot. | `localhost`, any name under `.localhost`, uppercase, a last label of digits only, and legacy numeric IPv4 spellings. |

Every port is decimal, from 1 to 65535, with no leading zero. An IPv4 literal and its
IPv4-mapped IPv6 form count as the same endpoint at the same port. Host names are compared
as written. A node's listen port is its own first endpoint's port.

A host name is a route and never an identity. The node resolves a peer's name with the
system resolver each time it dials, tries the addresses in the resolver's order under the
one dial deadline, and accepts whatever answers only if its certificate is bound to the
sealed key the manifest pins for that peer. A wrong or hostile answer from a hosts file or a
name server can make a peer unreachable. The dial stops waiting for resolution at its
deadline or on poison. A lookup already inside the system resolver may finish in the
background, with at most 64 lookups outstanding and no access to the dial's socket or keys.

## TLS parameters

The node drives OpenSSL from the native shim (`c/node.c`). Both directions use one context
with these settings.

| Setting | Value |
| --- | --- |
| Protocol | TLS 1.3 only (minimum and maximum) |
| Cipher suites | `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256` |
| Key exchange group | X25519 |
| Signature algorithm | Ed25519, for server and client certificates |
| Resumption | None: no session tickets and no session cache, so every connection proves both certificates |
| Record and certificate compression, renegotiation | Disabled |
| Connection use | One request and one response, then the connection closes |
| Records | A request or a response is a header record and a body record. A listener sends its two records and `close_notify` in one flush, so a response has one length on the wire. A dialing node sends no `close_notify`. |
| Socket options | `TCP_NODELAY` on every TLS socket; a listener corks the socket across a response |

A listener asks every caller for a certificate and lets a caller without one finish the
handshake as a caller bound to no sealed key. A certificate that is not exactly one DER
encoding, or whose key is not Ed25519, fails the handshake. So does a Certificate message that holds
anything after the leaf: a second certificate, the leaf again or one byte more. A dialing node holds
its endpoint to the same rule. An accepted connection has five seconds for its
handshake, five for its request header, five for a `/sign` or `/channel` body and five for the
response write. An outbound link has one deadline, set when it is dialed, for its connect,
handshake, request and reply.

OpenSSL validates no chain. The node replaces chain validation with the binding check of the
next section. Nothing is read from a trust store, and no name is resolved or compared.

## Certificate profile

Each process creates a fresh Ed25519 key at startup and one certificate for it. The key and
certificate last for the life of the process and are written nowhere.

| Field | Value |
| --- | --- |
| Format | X.509 v3, self-signed with the Ed25519 key |
| Serial number | 1 |
| Subject and issuer | `CN=btc-policy-node` |
| Validity | UTCTime `700101000000Z` to GeneralizedTime `99991231235959Z` |
| Subject public key | The 32-byte Ed25519 TLS key |
| Extension | One, not critical, OID `2.25.270205548249704595419336065827323936178` |

The extension value is 64 bytes: a secp256k1 ECDSA signature as `r` then `s`, each 32 bytes
big-endian, with low `s`. The signer is a key the manifest seals. The signed digest is

```text
tagged_sha256(tag, manifest_hash || tls_public_key)
tagged_sha256(tag, m) = SHA-256(SHA-256(tag) || SHA-256(tag) || m)
```

where `manifest_hash` is the 32-byte sealed manifest hash and `tls_public_key` is the 32-byte
Ed25519 key of the certificate.

| Signer | Tag |
| --- | --- |
| A member's sealed channel key | `btc-policy/tls-channel-binding/v0` |
| The sealed coordinator auth key | `btc-policy/tls-coordinator-binding/v0` |

The tags differ from the envelope and endorsement tags, so a binding signature is never a
valid signature of either kind.

The sealed channel and coordinator keys are secp256k1 keys. TLS 1.3 has no signature scheme
that lets a secp256k1 key authenticate a certificate, so a sealed key cannot be the TLS key
itself. The sealed key signs the TLS key instead, and the handshake proves possession of the
TLS key. A verifier needs only the manifest: it reads the Ed25519 key and the extension from
the peer's certificate and checks the signature under the sealed key it expects.

A verifier trusts nothing else in the certificate. The names, the serial number and the
certificate's own signature are not checked. The two validity dates are never compared with a clock or
with each other, but each must be a real date in one of two forms, `YYMMDDHHMMSSZ` as a UTCTime or
`YYYYMMDDHHMMSSZ` as a GeneralizedTime, from year 1 on and with no second 60. Because every field has a fixed
length, every certificate has one length, and so does every handshake.

A certificate is classified in this order: bound to the first member, in node order, whose
channel key verifies the extension under the channel tag; otherwise bound to the coordinator
if the coordinator auth key verifies it under the coordinator tag; otherwise bound to no
sealed key. A certificate with no extension, or one whose value is not 64 bytes, is bound to
no sealed key. A binding requires 324-byte DER on the wire, version 3, parameter-free Ed25519 SPKI,
and exactly one noncritical extension with the binding OID.

## Who is served

Under the routable form the listener serves TLS only. A connection that arrived at a local
address other than one of this node's own pinned endpoints is closed before the handshake.
A connection whose handshake fails is closed. Every other connection is read as what the
handshake proved of its caller.

| Caller | `POST /channel` | `POST /sign` | `GET /pending`, `/events`, `/healthz` |
| --- | --- | --- | --- |
| Certificate bound to a member's channel key | Served | Dropped | 401, or served with the read credential |
| Certificate bound to the coordinator auth key | Dropped | Served | Served |
| No certificate, or one bound to no sealed key | Dropped | Dropped | 401, or served with the read credential |

*Dropped* means the node closes the connection with no HTTP response. It decides when the
request line names the path, before it checks the method and before it reads any header or
body byte after that line. A request carrying the read credential to either write route is
dropped before its body is read, including on a connection with the route's certificate.

On a `/channel` connection the envelope's `sender` must be the member the certificate is
bound to. An envelope that names another member is refused `UNKNOWN_SENDER` before its
signature is read. The envelope signature check that follows is unchanged.

A node dials a peer only at the peer's pinned endpoints. The handshake fails unless the
endpoint's certificate is bound to the channel key sealed for that peer, so no request byte
is written to anyone else. A link to a remote escape operator fails its handshake unless the
certificate's Ed25519 key equals the pinned key. A plaintext link reaches `127.0.0.1` only.

Every outbound TLS link enters the poison guard's table before its first packet. Poison
aborts it during the handshake as it does during a write.

## Read credential

`[read_auth]` is an optional node-local table with one key.

```toml
[read_auth]
bearer_hex = "<64 lowercase hex characters>"
```

The value is 32 bytes chosen by the operator of that node. A request carries it as

```text
Authorization: Bearer <64 lowercase hex characters>
```

A read is authenticated by the coordinator's certificate or by exactly one `Authorization`
header whose value equals that text. A value of the right length is compared over every
byte whatever the first difference is. The check runs after the method, path and header
checks and before the read handler, so it reads no node state and takes neither the sign
lock nor the `/pending` snapshot permit. An unauthenticated read gets HTTP 401 with an empty
body:

```text
HTTP/1.1 401 Unauthorized
Content-Type: application/json
Content-Length: 0
Connection: close
```

An authenticated read is answered as on loopback. Without `[read_auth]`, only the
coordinator's certificate reads.

Startup exits 127 when the credential's bytes equal the x coordinate of the coordinator auth
public key or the escape operator credential, when they equal the verifier of either PIN slot
or either slot accepts their text as its PIN, or when they are a private key whose public key is
the coordinator auth key. The PIN slots are the ones the guardian holds in locked memory from
its ceremony (`MAN-21`). The table is refused on a
loopback manifest (exit 128), where reads stay unauthenticated. The node wipes its copy of
the header value when its serving loop returns. A process killed by a signal does not run
that pass.

## Listen address

Under the routable form the listener binds the host of the node's own first endpoint, with
`listen_port`: the literal's address, or the first address its host name resolves to. The
optional top-level key `listen_addr` names another local address:

```toml
listen_addr = "0.0.0.0:<listen_port>"
```

Its host is `0.0.0.0`, `[::]` or a routable IP literal, never a name, and its port must
equal `listen_port` (exit 125 otherwise). `[::]` takes IPv4 connections too. The key is
refused on a loopback manifest (exit 128).

Whatever address is bound, a connection is served only where one of the node's pinned
endpoints is. The node reads the local address and port the connection arrived at, writes
them as a canonical endpoint, with an IPv4 connection to an IPv6 socket as its IPv4 address,
and compares that text with:

- each pinned IP literal endpoint, an IPv4-mapped one as its IPv4 address;
- for each pinned host name, every address the name resolved to once at startup, with the
  endpoint's port. A name that resolves to nothing stops the start (exit 130). A later
  change of the name's addresses takes effect at the next start.

Any other arrival is closed before the handshake. A served request is bound to the pinned
endpoint as the manifest writes it, the first one on a tie, so a host name endpoint stays
that name in every digest.

## Escape operator

`[escape_operator]` is node-local and takes exactly these keys. An unknown key exits 14 and
a missing one 15.

| Key | Value |
| --- | --- |
| `recipient` | Integer below 2³². The identifier bound into every proof. |
| `credential_hex` | 64 lowercase hex characters: the 32-byte key of the session's HMAC-SHA-512 proofs. |
| `endpoint` | `127.0.0.1:<port>`, or a routable `host:port` in the manifest's routable form. |
| `tls_pubkey_hex` | 64 lowercase hex characters: the Ed25519 public key of the wallet's TLS certificate. Required with a routable endpoint and refused with a loopback one (exit 119). |

A loopback endpoint is dialed in plaintext. A routable endpoint is dialed over TLS 1.3 with
the parameters above, and the handshake completes only if the wallet's certificate carries
the pinned Ed25519 key. That certificate needs no binding extension. The node holds its
channel-bound certificate on the link and presents it if the wallet asks for one.

The exchange inside the link is the same in both cases: `POST /session` and `POST /export`
on one connection, with HMAC-SHA-512 proofs keyed by the credential over the wallet ID, the
recipient, the parent txid and one fresh 32-byte value from each side. The credential never
crosses the link. The frames are in the node reference.
[Escape operator export](node.md#escape-operator-export)

## Peer-delivery report

Under the routable form `GET /healthz` carries one more member, `peers`: an array with one
row for every other member, in node order. A loopback node's `/healthz` has no `peers`.

```json
{"member": 4, "ok": false, "failing_since": 1798675200}
```

| Member | Meaning |
| --- | --- |
| `member` | The peer's node id |
| `ok` | `true` while `failing_since` is `null` |
| `failing_since` | The Unix second at which a delivery to the peer was first given up unanswered since the peer's last reply, or `null` |

A delivery attempt that ends with any of the four channel replies (accepted, rejected,
unknown candidate, rate limited) clears the peer's row. An attempt that ends with a
transport error, a deadline or any other reply marks the row unanswered. When a Carrier relay
or partial is given up at its deadline while the row is unanswered, `failing_since` takes that
second and keeps it until the next reply. Local poison cancellation leaves the report unchanged.

The report is derived from transport outcomes alone. No request content, PIN class or arm
state reaches it, and no node signs, arms, releases or refuses because of it. The alert
threshold belongs to the operator's poll and is not part of the node.

## Test vectors

The vectors are in `tests/vectors/f74_tls.json`. `tests/node/tls_checks.py --write` derives
the file from fixed test keys: each key is the SHA-256 of a label, and none guards anything.
The file holds the extension OID, both tags, a manifest hash, the coordinator's key pair,
three members' key pairs, a read credential and eighteen certificates. Each certificate
carries the class a node with that manifest gives it.

| Class | Meaning |
| --- | --- |
| 0 | Unusable: not one DER certificate, or its key is not Ed25519 |
| 1 | Bound to no sealed key |
| 2 | Bound to the coordinator auth key |
| 4 + *i* | Bound to member *i*'s channel key |

| Case | Class | Certificate |
| --- | --- | --- |
| `member-0` | 4 | Member 0's channel key signs under the channel tag |
| `member-2` | 6 | Member 2's channel key signs under the channel tag |
| `coordinator` | 2 | The coordinator auth key signs under the coordinator tag |
| `unbound` | 1 | No extension |
| `stranger` | 1 | A key the manifest does not seal signs under the channel tag |
| `member-under-coordinator-tag` | 1 | Member 1's channel key signs under the coordinator tag |
| `coordinator-under-channel-tag` | 1 | The coordinator auth key signs under the channel tag |
| `other-manifest` | 1 | Member 0's channel key signs over another manifest hash |
| `high-s` | 1 | Member 0's signature with `s` above half the group order |
| `other-tls-key` | 1 | Member 0's signature for one TLS key, carried by a certificate for another |
| `der-proof` | 1 | Member 0's signature in DER instead of 64 bytes |
| `p256-key` | 0 | A P-256 key in place of Ed25519 |
| `critical-false` | 0 | Member 0's proof, with the extension's default `critical` flag stated |
| `long-form-key` | 0 | Member 0's proof, with the key's length in the long form |
| `long-form-subject` | 0 | Member 0's proof, with the subject's length in the long form |
| `unused-bits` | 0 | Member 0's proof, with one bit of the signature declared unused, and set |
| `truncated` | 0 | `member-0` without its last byte |
| `trailing-byte` | 0 | `member-0` followed by one zero byte |

The `node-tls` gate stage regenerates the file and compares it, classes every certificate
with the harness's own reader of this profile, and has the node's classifier class them
(`node-test tls-vectors`). It then puts the test binary's fault worker behind a TLS listener
and checks who is served, before and after the worker poisons itself.

`member-0` in full:

```text
member 0 channel key (private)  c7b52074a8c966eea5d473ef8954de7564e52accd31078e20a0f25a0e21d1b53
member 0 channel key (public)   02602681740d1bbdc661757665bf9ec0f6f622035ebdf75b9613a8205f761c2ae6
manifest_hash                   f1c3f7a7075f83131dc31d69cb6d75c819c4114d81446c751d3769d231fedd9c
tls_public_key                  86c329d533c54843354039bb4806ed65d9ba29b4378b2601758e34ea61c634f9
signed digest                   c9c529c8fb10392d0dec279715ec4ec82316c6bf427a8f5eb627f1150ed7d3b7
extension value (r || s)        3f6a4e0ab276531c3136edc49013d6f5346f7c8a58c5f4cdb8547dfa1298c43e
                                2d9ba1f0413e60b6709c724b1d13437ec7effbbe08bd9fdca0b8462318fe0387

certificate (324 bytes)
308201403081f3a003020102020101300506032b6570301a3118301606035504030c0f6274632d70
6f6c6963792d6e6f64653020170d3730303130313030303030305a180f3939393931323331323335
3935395a301a3118301606035504030c0f6274632d706f6c6963792d6e6f6465302a300506032b65
7003210086c329d533c54843354039bb4806ed65d9ba29b4378b2601758e34ea61c634f9a35c305a
30580614698396c7d985c6d48ac9f088ccc6a29b8ad9fb3204403f6a4e0ab276531c3136edc49013
d6f5346f7c8a58c5f4cdb8547dfa1298c43e2d9ba1f0413e60b6709c724b1d13437ec7effbbe08bd
9fdca0b8462318fe0387300506032b6570034100c66911787c639725be37386952cb12becc23a206
695103d9340c61d391d2a57888b134e492678072f0a52a49c54924a4a33387a7605058bece31ae88
c8c66c00
```

The signature is deterministic (RFC 6979), so the file is reproducible byte for byte.
