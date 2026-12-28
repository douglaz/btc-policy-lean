# Transaction group validator

Use `btc-policy-verify validate <artifact-dir> <request-file>` with a verified
set of the five public ceremony files. The command loads the artifacts first and admits only revision-5 vaults
(Protocol v2: one Escape per Spend, no fee rungs and no claw-back).
See the [trust boundary](trust-boundary.md) and the [build and install recipe](cli-reference.md#build-and-run).

## Request file

Supply a regular UTF-8 file of at most 100,663,296 bytes (96 MiB). The check follows
symlinks and enforces the limit both on metadata and while reading. The limit includes
JSON and base64. It holds a group at `OPR-35`'s 64 MiB of full previous transactions.

The root has exactly one member. Object member order is flexible, and duplicate
decoded names, unknown fields, missing fields and trailing JSON values are refused.
The JSON reader limits nesting to 64 below the root. The complete field grammar is
as follows. Each quoted placeholder stands for a JSON string.

```json
{"refresh":{"wallet_id":"<hex>","refresh":"<PSBT>"}}
{"spend":{"wallet_id":"<hex>","spend":"<PSBT>","escape":"<PSBT>"}}
```

The removed `escape_bumps` field and the removed `clawback` arm refuse as
`request:schema`. All PSBT strings use
standard base64 with the required padding and zero unused bits. The `wallet_id`
string has exactly 64 lowercase hexadecimal characters and must equal the ID
derived from the sealed vault. Ownership is checked separately against the
sealed script even when the hint matches.

## PSBT and transaction framing

Only PSBT v0 is accepted. The magic is `70736274ff`. Map entries have minimal
CompactSize key and value lengths. Each map ends with a zero key length.
Full keys must be unique within a map. There is one input map per input and one
output map per output, with no bytes after the final map.

| Map | Key type | Admitted value and key data |
| --- | --- | --- |
| Global | `0x00` unsigned transaction | Required, no key data. Legacy transaction bytes. |
| Global | `0xfb` version | Optional, no key data. Four little-endian bytes equal to zero. |
| Input | `0x00` non-witness UTXO | Required. See [Full parents](#full-parents). |
| Input | `0x01` witness UTXO | Required, no key data. Exactly one serialized transaction output. |
| Input | `0x03` sighash type | Required, no key data. Four little-endian bytes equal to `1` (SIGHASH_ALL). |
| Input | `0x05` witness script | Optional, no key data. The sealed vault witness script. |
| Input | `0x06` BIP32 derivation | Compressed curve point as key data. Four-byte fingerprint followed by zero or more four-byte child numbers. |
| Output | `0x01` witness script | Optional, no key data. Its SHA-256 witness program must equal the output's P2WSH script. |
| Output | `0x02` BIP32 derivation | Same key and value framing as input derivation. It can select a refusal code and cannot establish ownership. |

Every other key type is refused, including partial signatures, final scripts,
redeem scripts, global extended keys, PSBT v2 and proprietary keys.

Transactions use little-endian version and locktime, CompactSize input and output
counts, 32-byte wire txids, little-endian vout and sequence, length-prefixed scripts
and little-endian unsigned 64-bit output amounts. The unsigned member uses legacy
framing, empty scriptSigs and no witness. The parser requires exact framing and
minimal CompactSize encodings. Each input's witness UTXO is the coordinator's claim
about the spent output. The validator checks it against the sealed vault script; the
node grounds it against the chain (POL-2).

Sums, fee subtraction and fee-cap comparisons use unbounded natural numbers.
Outputs exceeding inputs refuse at stage 2. There is no additional money-range
check. The fee is the difference between the claimed input sum and output sum.
It may equal 10% of the input sum. The display's outflow is the sum of outputs
whose scripts differ from the sealed vault script. The fee cap comes before the Hot
budget (POL-6). The budget charges a member with a Hot output that output's value, that of
every other Hot output and the fee (POL-11). After the Hot budget, as SPN-26 orders it, an
output below the dust threshold of its own script type is refused (CHN-19). The threshold is
Bitcoin Core's default: P2WPKH 294 sat, P2WSH and P2TR 330, P2SH 540, P2PKH 546, and Core's
`GetDustThreshold` at 3000 sat per 1000 vB for any other script. The node's core uses the same function.

Outputs are classified with vault change first and the escape descriptor before
the Hot allowlist (CHN-30). The Escape must deliver
`delivered × 100 ≥ total_input × escape_coverage_pct`, where `delivered` is every
output not paying the vault; equality passes. A Refresh has 1 to 24 inputs, and a
Refresh and the Escape use nVersion 2, nLockTime 0 and nSequence `0xfffffffd` on
every input (CHN-14, CHN-15, CHN-18).

### Full parents

CHN-22 requires every input of every PSBT a user signs to carry its full previous
transaction (`non_witness_utxo`), hashing to the input's txid with an in-bounds vout and
agreeing exactly with the `witness_utxo`; OPR-24 runs the member checks against it, and
OPR-46 strips it from the wire PSBTs only after that verification. This validator reads the
files before the user signs, so it refuses an input without its full parent. `checkPrevouts`
parses each parent, checks its txid and the vout, requires a `witness_utxo` that decodes as
exactly one output, and requires the two outputs to be equal. The validator also requires
SIGHASH_ALL, no scriptSig or witness, no repeated outpoint, the sealed input witness script
when one is supplied, and a vault script on every output it spends.

`btc-policy-operator spend submit`, `refresh submit` and `freeze` run the same check on the
signed files, where a parent may be absent (OPR-45). One that is present must pass. A node
refuses a `/sign` PSBT that still carries one (SPN-8), so the program strips them.

## Display

```text
vault <wallet_id hex> authorization (caller hint; the sealed state is authority)
<label>: <fee> sat fee, <outflow> sat leaving the vault, <n> input(s)
  output <i>: <sat> sat to <payee>[ (vault change)]
```

The bracketed suffix is appended without brackets when the output pays the vault.
Output indices start at zero and follow unsigned transaction order. The header
uses the sealed ID. The display renders one header followed by members in this order.

| Arm | Member labels |
| --- | --- |
| Refresh | `vault-refresh transaction` |
| Spend | `primary hot-destination transaction`, then `escape-destination transaction` |

Witness version zero uses Bech32. Versions 1 through 16 with 2–40 byte programs
use Bech32m. The human-readable prefix is `bc` on bitcoin, `tb` on signet and
`bcrt` on regtest. P2PKH and P2SH use Base58Check with version bytes 0 and 5 on
bitcoin, and 111 and 196 on signet and regtest. Other scripts are lowercase hex.
Each line ends in LF, including the last. An accepted validation writes only
the display on stdout and writes nothing on stderr. The library also returns
the BIP143 digests in member and input order.

## Refusals and exits

Exit 0 means the command accepted the request or printed help. Exit 1 means a
refusal or stream failure. A validation refusal writes two LF-terminated stderr
lines, the code followed by the exact explanation below, with empty stdout.
A stdout write or flush failure can leave earlier bytes in that stream. If
stderr itself fails, the two lines may be unavailable. Exit 2 is a usage error
and writes the applicable synopsis to stderr.

### Code rules

`vault:<reader-code>` wraps the [ceremony reader code](trust-boundary.md#reader-refusals).
It occurs before the request is opened. Request codes use the `request:` prefix.

| Request reason | Rule | Clause |
| --- | --- | --- |
| `missing` | Request path does not exist | Local file contract |
| `inaccessible` | Metadata, open or read fails for another reason | Local file contract |
| `not-regular` | Resolved path is not a regular file | Local file contract |
| `oversized` | Request file exceeds 96 MiB | Local file contract, OPR-35 gap |
| `invalid-utf8` | Bytes are invalid UTF-8 | Local file contract |
| `duplicate-member` | Duplicate decoded JSON member name | OPR-20 |
| `json-trailing-data` | Data follows the JSON root | OPR-20 |
| `json-depth` | Excess nesting | OPR-20 |
| `json` | Invalid JSON syntax or string escape | OPR-20 |
| `schema` | Wrong root, arm or field set | OPR-20, OPR-21 |
| `member-type` | Wrong payload, field or array entry type | OPR-20 |
| `wallet-id-form` | Hint is not 64 lowercase hex characters | OPR-22 |
| `wallet-id-mismatch` | Hint differs from the sealed ID | OPR-22 |

For stage 2, prepend `stage-2:<member>:` to each reason below. The member is
`refresh`, `spend` or `escape`. For the policy and classification reasons, `escape`
prepends `escape:` to the check name after the policy code. This leaves parser and
input-check reasons unchanged.

| Stage-2 reason | Rule | Clause |
| --- | --- | --- |
| `base64` | Noncanonical PSBT string | OPR-20 |
| `psbt-magic` | Wrong PSBT magic | OPR-24 |
| `map-framing` | Malformed map entry or trailing data | OPR-24 |
| `map-counts` | Too few or too many maps | OPR-24, POL-7 |
| `duplicate-key` | Repeated full map key | OPR-24 |
| `key-data` | Unexpected data on a singleton key | OPR-24 |
| `key-type` | Unadmitted key type in the map | OPR-24 |
| `psbt-version` | Invalid version field or version other than zero | OPR-24 |
| `missing-transaction` | Global unsigned member absent | OPR-24 |
| `transaction-framing` | Bad unsigned transaction framing | OPR-24 |
| `sighash-value` | Sighash field is not four bytes | CHN-22 |
| `bip32-derivation` | Invalid derivation key or value framing | OPR-24, POL-4 |
| `output-witness-script` | Script disagrees with the output P2WSH program | OPR-24 |
| `signed-input` | Member carries a scriptSig or witness | OPR-24, CHN-22 |
| `duplicate-outpoint` | Same txid and vout recur in one member | OPR-24, CHN-22 |
| `sighash-type` | SIGHASH_ALL missing or wrong | OPR-24, CHN-22 |
| `missing-non-witness-utxo` | Full previous transaction absent | CHN-22, OPR-24 |
| `non-witness-utxo` | The full previous transaction does not decode, has another txid, lacks the vout or gives another output than the witness UTXO | CHN-22, OPR-24 |
| `missing-witness-utxo` | Witness UTXO absent | CHN-22, POL-7 |
| `witness-utxo-framing` | Witness UTXO fails exact output decoding | CHN-22 |
| `witness-script` | Supplied input witness script differs from the sealed script | CHN-22 |
| `overspend` | Outputs exceed the claimed inputs before policy evaluation | OPR-24 |
| `vault-script` | Sealed template cannot produce a vault witness script | CHN-1 |
| `destination-script` | A derivation or destination script construction error prevents a membership decision | POL-4, POL-5 |
| `PSBT_INCONSISTENT:psbt_consistency` | Policy input structure is inconsistent, or, after the Hot budget, an output is below its script type's dust threshold | POL-7, CHN-19, SPN-26 |
| `UNKNOWN_INPUT:input_ownership` | An input fails vault membership | POL-9 |
| `DEST_NOT_ALLOWED:destination_allowlist` | First foreign output has no derivation hint | POL-10 |
| `CHANGE_NOT_DERIVABLE:verified_change` | First foreign output has a derivation hint | POL-10 |
| `FEE_EXCEEDS_CAP:fee_cap` | Fee exceeds 10% of inputs | POL-12 |
| `HOT_BUDGET_EXCEEDED:hot_budget` | A Hot member's outflow plus its fee exceeds the sealed limit | POL-11 |
| `PSBT_INCONSISTENT:transaction_class` | Outputs mix classes or vault outputs outnumber inputs, or the Escape misses the sealed coverage | CHN-30, POL-10, CHN-21 |

### Exact second lines

For stage 2, the `PSBT_INCONSISTENT` row takes precedence over all member
rows. Clause references describe the rule associated with a code. The sentences
themselves are local wording under OPR-9.

| Refusal family | Rule and clause | Second stderr line |
| --- | --- | --- |
| `vault:` | Ceremony reader refusal, OPR-13 | The public ceremony artifacts could not be verified. |
| `request:` | Request reasons above, OPR-20 to OPR-22 and local file rules | The signing request could not be read or matched to the sealed vault. |
| `stage-2:*:PSBT_INCONSISTENT` | Stage-2 inconsistency, OPR-24, POL-7, POL-12 and CHN-30 | The transaction is inconsistent with the validation rules. |
| `stage-2:refresh:*` | Other Refresh member reasons above, OPR-24 | The refresh transaction failed validation against the sealed vault. |
| `stage-2:spend:*` | Other primary member reasons above, OPR-24 | The spend transaction failed validation against the sealed vault. |
| `stage-2:escape:*` | Other Escape member reasons above, OPR-24 | The Escape transaction failed validation against the sealed vault. |
| `stage-3:refresh:PSBT_INCONSISTENT:transaction_class` | Wrong Refresh class, OPR-25 | The transaction is inconsistent with the validation rules. |
| `stage-3:group:self-pair` | Same unsigned transaction twice, OPR-25 | The spend and Escape must be different unsigned transactions. |
| `stage-3:group:escape-pair` | Both members escape-class, OPR-25 | The spend and Escape cannot both pay only the escape destination. |
| `stage-3:spend:PSBT_INCONSISTENT:transaction_class` | Wrong primary class, OPR-25 | The transaction is inconsistent with the validation rules. The spend must be hot-class. |
| `stage-3:escape:PSBT_INCONSISTENT:escape:transaction_class` | Wrong Escape class, OPR-25 | The transaction is inconsistent with the validation rules. The Escape must be escape-class. |
| `stage-3:group:input-set` | Unequal or empty input sets, OPR-25 | The spend and Escape must spend the same non-empty set of outpoints. |
| `stage-3:escape:sequence` | Escape sequence fault, CHN-15 and OPR-25 | Every Escape input must have nSequence 0xfffffffd. |
| `stage-5:spend:locktime` | Nonzero primary locktime, CHN-18 | The spend must have zero nLockTime. |
| `stage-5:spend:version` | Primary version other than 2, CHN-18 | The spend must use transaction version 2. |
| `stage-5:escape:locktime` | Nonzero Escape locktime, CHN-14 and OPR-25 | The Escape must have zero nLockTime. |
| `stage-5:escape:version` | Escape version other than 2, CHN-14 and OPR-25 | The Escape must use transaction version 2. |

The stage numbers are local labels. Stage 2 is OPR-23's step 1, each member. Stages 3
and 5 together are its step 2, the group shape and each member's version, nLockTime and
nSequence. The display (step 3) and the sighash digests (step 4) are built only after
every check passes, and signing (step 5) is outside the validator. No refusal uses
stage 1 or 4.

### Stream failure

| Refusal family | Rule and clause | Second stderr line |
| --- | --- | --- |
| `output-write` | Standard output write or flush failure, local CLI contract | Could not write or flush standard output. |

[Validator conformance record](../conformance/transaction-group-validator.yml)
