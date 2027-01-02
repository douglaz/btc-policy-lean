# Operator guide

This guide takes an operator from nothing to a vault that spends, freezes and recovers. Each
section is one flow. Each step is a command and the output to expect. Section 1 says who
holds what. Section 13 is a rehearsal on one machine that runs the main path of sections 2
to 10 against a regtest chain: do it before anything else.

The commands come from three installed programs: `btc-policy-node` (a guardian),
`btc-policy-operator` (everything else) and `btc-policy-verify` (the offline check).
[Build and install](cli-reference.md#build-and-run)

`btc-policy-operator` prints `refused: <reason>` and exits 1 when a command refuses an
option or operation. An unrecognized command or an argument list the parser cannot read
prints usage and exits 2, and so does a fault in an option: one that is missing, unknown, given twice or no number,
or a `--core` that is not `127.0.0.1:PORT`. `status` exits 3 when
something needs attention. `watch` exits 3 when it raised an alert, and 1 when nothing took a line of
it (section 7). `backup verify` exits 3 when a check was not run.

## 1. Who holds what

A vault is 3-of-5: five guardians, any three of which sign. No machine ever holds two
guardians' secrets. Nothing in this table is ever copied to another row.

| Who | Machine | Holds | Never holds |
| --- | --- | --- | --- |
| Guardian 0 to 4 | One host each, with its own Bitcoin Core (`txindex=1`) | Its running process, which holds its key, PIN slots and host credentials | Another guardian's secrets |
| Coordinator | The operator's desk | The public sealed set, the coordinator key, the journal | Any guardian key, PIN slot, user key or cold key |
| User | A signer of the user's choice | The user key and the two PINs. The user types a PIN at the coordinator's desk for each spend | Guardian or cold keys |
| Cold key holders | Three separate signers, offline | One recovery key each | Anything else |
| Escape wallet | One host with Bitcoin Core | The escape keys in a Core wallet, the escape credential, its TLS seed | Guardian, user or cold keys |

The two PINs are the Normal PIN, which spends, and the Duress PIN, which looks the same to
everyone watching and freezes the vault. Each guardian holds both as two unlabelled slots.

**One process, one key.** A guardian draws its signing and channel keys on its own host and
keeps them in locked memory. It hashes the PINs during setup and retains two unlabelled slots.
The guardian disables core dumps. A guardian that stops takes its keys with it. A 3-of-5 vault
survives two lost guardians. Keep guardian hosts out of snapshots, hibernation, live migration
and cloning.

## 2. Start each guardian

Run the guardian in a dedicated session on its own host. Give it the endpoint that peers will
use, its Bitcoin Core address and any local bind override. A routable guardian with several
pinned endpoints takes repeated `--endpoint` arguments, in order. For a rehearsal on one
machine, give each guardian a different loopback port.

```sh
btc-policy-node --endpoint 127.0.0.1:18500 --backend 127.0.0.1:18443
```

Type Bitcoin Core's `user:password` at the prompt on that host. If the setup includes a test
escape operator, add `--escape-credential` at startup and enter its 64 lowercase hex characters
on the second line. The terminal suppresses echo for both. Keep both credentials on the
guardian host. Use a loopback Core address or an address reached over a network you keep
private or encrypt.

The guardian checks Core, binds the port and displays one pairing code. Keep that screen and
process open. Carry the code directly to the coordinator prompt. Keep the code out of command
arguments, files, terminal logs and other people's view. Someone who reads it before you use
it can pair the guardian first. If that happens, stop that guardian and start a new one.

## 3. Set up the vault

Generate the user, recovery and escape keys on the devices that hold them. Generate the
coordinator auth key on the freshly installed coordinator. Store and back it up under the
custody plan. Its loss disables Normal spending.

```sh
btc-policy-operator key new --out desk/coordinator.key
btc-policy-operator setup --key desk/coordinator.key --out desk/vault
```

Use a new output path whose parent belongs to you and cannot be written by another user.
Use `--read-credential-out desk/guardian-bearers` when requesting read credentials on a
routable vault. The credential file must be outside the output folder. Setup writes one
line per guardian, with its index, one space and 64 lowercase hex characters. Use that
file with `status --bearers`, `pending --bearers` or `watch --bearers`.

Setup asks for the network, the user and recovery public keys, their recovery timelock,
the escape descriptor, the Hot allowlist, the policy and each pairing code. The optional
`--input FILE` takes the same input as one JSON text, as defined by WIR-14. Supply codes
through the interactive prompts or an input pipe. A pairing code has a checksum for typing
mistakes. Someone who replaces the code can point setup at a guardian of their own.
Compare the screens before entering either PIN.

Set each sealed policy value deliberately. The standard Hold and duress delay are six hours
each. The commitment age has to cover the Hold plus combine slack. The duress delay is a
ceiling. A prior Hot spend in its fire window can shorten it. If you set the Hold below the duress
delay, a payment made with the Duress PIN can end the quiet time early: setup shows what remains of it and
goes on only when you type `yes`. Setup reports the floor under
its stated conditions, and the relative wait consensus enforces for every escape `older`.
An `older(65536)` enforces no wait.

**What escape wallet to make.** The sweep after a duress PIN goes to this wallet, perhaps while someone
still holds you. So nobody, you included, may be able to empty it quickly or with one key. Make three
keys, each on a device of its own that you use for nothing else. Keep each in a different place and none
at home. Any two of them can then spend, and only fourteen days after the coins arrived, so you can also lose
one. That wallet has this descriptor:

```text
wsh(and_v(v:older(2016),multi(2,KEY1,KEY2,KEY3)))
```

Put in place of each `KEY` what its device exports, followed by `/0/*`: the fingerprint and path in brackets,
then the extended public key, such as `[d34db33f/48'/0'/0'/2']xpub6E…/0/*`. Write `2016` exactly as it is: it
is a number of blocks, about fourteen days, and some larger numbers mean a shorter wait or none.

On mainnet setup, every guardian and the offline verifier refuse an escape wallet that one key can spend, or
that can be spent without a relative lock of fourteen days, and say which of the two it is. On a test network setup only warns. Every
wallet of a single key, every multisig without the lock and every Taproot wallet (`tr`) is refused. So is a wallet
with a later way out for one key. No program can see who holds a key or where it lies, or whether you still
can spend: [prove that with the keys](#9-check-a-backup) before you fund the vault.

**For hardware signers.** Choose the wallet policy option before proceeding. Supply the user
account `user_xpub` and the three `recovery_xpubs`, with their origins, in place of their
definite keys. The user and each recovery holder make a dedicated account on their own device
whose origin path ends at a hardened step. The guardian provides its own parent public key
during pairing. Setup derives the vault keys at `/0/0` and publishes `wallet-policy.json`.
Register that policy on every participating device and check the first address before funding.

Confirm the recovery timelock before setup pairs. The prompt includes the raw sequence,
elapsed time and earliest expected maturity for a coin confirmed now. Below the standard
180-day lock on mainnet, type the displayed duration. The guardian's mainnet pilot setting
is a separate decision made on each host.

## 4. Confirm, prepare and start

After all endorsements arrive, read all the values shown at one guardian and compare the
check code on every guardian with the code on the coordinator. Make sure each screen is that
of the intended guardian. Type `yes` only when all agree. If a code is absent or differs,
stop before entering either PIN. If you find the discrepancy later, treat both PINs as
disclosed and use fresh ones for a fresh vault.

Enter the Normal PIN twice and the Duress PIN twice, using clearly different values of 1 to
63 bytes each. The coordinator suppresses echo, keeps the PINs in locked memory and sends
them only over the authenticated setup connections. A compromised coordinator can read or
substitute both PINs. Guardians independently hash the two PINs into their own slots.

Setup prepares every guardian, publishes the public set under `desk/vault/sealed/`, and sends
the starts. It says `Vault ready` after every guardian answers under this setup's own attempt.
Wait for that line and verify the deposit address before funding. Back up the sealed set
as a unit. The configuration is the public `configuration.toml` in the set and is identical
for all guardians. `desk/vault/record/` holds the independence evidence and any required
typed timelock confirmation.

If setup reports that it started no guardian, retry with the same coordinator key and the
living guardians. Use a new output folder and supply their original pairing codes again.
If setup sent a start or found another attempt serving, stop every guardian and begin again
with new processes only if no other run has said that the vault is ready. If setup published
the set before the interruption, do not fund it and remove the set and any read-credential
file named in the report.
An interrupted write may leave a public staging directory beside `sealed/`. Inspect the
output folder, remove any residue from the failed run and give the next run a fresh output
name. The output directory alone cannot establish readiness.

### The deposit address

The vault has one address, which comes from the sealed descriptor. There is no index, so every deposit reuses
it. `receive` reads the sealed folder alone and works whatever state the guardians are in:

```sh
btc-policy-operator receive --sealed desk/vault/sealed
```

**Before the first deposit to a mainnet vault, derive the address again with Bitcoin Core**, which reads descriptors
and writes addresses with code of its own, and compare the two byte for byte. A program that derives a wrong address sends the money
where nobody can spend it, and nothing shows that before the deposit. This Core needs no chain and no connection:

```sh
D=$(mktemp -d)
bitcoind -datadir="$D" -chain=main -connect=0 -listen=0 -rpcport=18555 -daemonwait
check() { bitcoin-cli -datadir="$D" -chain=main -rpcport=18555 "$@"; }
check getdescriptorinfo "$(cat desk/vault/sealed/descriptor.txt)"
address=$(btc-policy-operator receive --sealed desk/vault/sealed); echo "$address"
core_address=$(check deriveaddresses "$(cat desk/vault/sealed/descriptor.txt)" | tr -d '[]" \n'); echo "$core_address"
[ -n "$address" ] && [ "$address" = "$core_address" ] && echo same
check stop
```

`descriptor` in the first answer is the text of `descriptor.txt`, and its `older(N)` is the vault's Recovery
timelock. Then come the address that `receive` prints, Bitcoin Core's address and `same`. If the descriptor
differs or `same` is missing, do not fund the vault. Use the Bitcoin Core version of the [library table](libraries.md), and `-chain=signet` or
`-chain=regtest` for a vault of that network. This finds a mistake of the program. It does not find a descriptor
that a hostile ceremony made.

### Register the vault on each device

For a vault made [for hardware signers](#3-set-up-the-vault), on any network: the user's device and the
device of every recovery key register `wallet-policy.json` and prove that they mean this vault. Until all have, do not fund it.

1. Work on a machine that is not the coordinator's, with a copy of the sealed set. First show that this copy is the
   federation's. Read `expected_manifest_hash` from the values shown at each guardian's
   endorsement and retain that public value for the comparison.

   All five must name one value. Four are not enough: a hostile coordinator can seal one guardian's real keys beside keys
   of its own. Then check the copy against that value:

   ```sh
   btc-policy-operator backup verify sealed --expect-generation HASH
   ```

   It must exit 0, or 3 when only the two optional proofs are missing, and say that `wallet-policy.json is this vault's wallet policy`.

2. Print the vault's address on that machine: `btc-policy-operator receive --sealed sealed`.
3. Give the device a name for the vault with the `descriptor_template` and the `keys` of `wallet-policy.json`, in the vendor's own tool.
   Read the template on the device once: `/**`, or `/<0;1>/*` for it, stands after every key. A device that keeps no
   registration gives back a code, which its tool needs at each signature: keep it with the file.
4. Have the device show the address at index 0 of the first branch, `0/0`. It must be the address of step 2, character for character.

The address is a hash of the script, so one match covers every key, their order, the threshold and the timelock at
once. Reading the extended keys on a small screen does not replace it. The device cannot do this for you: it registers
another guardian's key, two keys exchanged or another lock without a word, and shows another address. **After a mismatch,
do not fund the vault.**

A device that is registered later or again passes the same comparison before it signs. At a Recovery without
a sealed set, compare it with Bitcoin Core's address for the descriptor backup:

```sh
bitcoin-cli deriveaddresses "$(jq -r .vault_descriptor descriptor-backup.json)"
```

### Balance

`balance` asks the coordinator's own Bitcoin Core (section 5) for every confirmed coin of the vault:

```sh
btc-policy-operator balance --sealed desk/vault/sealed --core 127.0.0.1:8332 --core-auth desk/core.auth
```

```text
tip height 114, median time past 1798629811
coin d9bc0762dce350b9ee479d8eaae05faaffa939f20460493ed2ab933ebd1a33fc:0 50000000 sat: spendable at median time past 1798630322, 511 s after the tip's 1798629811; confirmed at height 114
coin eb18670fe10fdf4438ed6f326395e9ec346a8056c0423ae8d43169ad5b966f39:0 100000000 sat: spendable at median time past 1798629622, 0 s left, reached at the tip's 1798629811; confirmed at height 102
earliest maturity at median time past 1798629622
confirmed-chain total, not available-to-spend value: 2 coin(s), 150000000 sat
```

The seconds are what is left, at the tip's median time past, until two cold keys can move that coin
(section 8). A new coinbase output also waits for the height on its line. The total is a confirmed-chain total, never available-to-spend value: a coin whose vault spend is in
the mempool keeps counting until that spend confirms, and a new coinbase output counts too. An empty vault has
0 coins and exits 0. `--backup` with the `descriptor-backup.json` in place of `--sealed` needs nothing else of the
vault, so the time can be read when the desk is gone.

Once a coin is past 2/3 of the vault's timelock, and again past 5/6, `balance` warns on standard error that two recovery
keys can spend it when the lock has run out. Refresh the vault then (section 5).

## 5. Spend, refresh and freeze

The coordinator plans, the user reads and signs, the coordinator submits. `--core` is the
coordinator's own Bitcoin Core on `127.0.0.1`, and `--core-auth` a file that holds
`user:password` in one line, such as Core's own `.cookie`. The file must be yours alone (mode 0600),
no symbolic link and at most 4096 bytes. It is read again for each call, so a restarted Core needs no
new command.

`spend plan`, `refresh plan`, `recover plan`, `recover finalize` and `balance` first scan that Core's whole
UTXO set for the vault's coins. On mainnet this takes minutes, and hours on a slow disk. The
command waits for as long as it takes and shows progress on standard error. It then adds the blocks
that arrived meanwhile and checks each coin against its own block. A command that says
`Bitcoin Core did not answer` is trying again. Ctrl-C during this step ends the command with exit 1
and nothing composed or sent. Bitcoin Core may still finish that scan, and the next run waits for it.

**A vault has room for a limited number of payments and Refreshes.** Each guardian keeps a history
of requests whose user signatures it verified, even if a later check refused the request. `status`
shows whether each guardian has used less than 50 percent, at least 50, at least 80, or at least
95. It also says when a guardian gives no usable figure. `watch` raises `HISTORY_NEARLY_FULL` at 80 or 95 percent and when an
answering guardian omits the figure or reports an invalid one.

When `status` says **The vault needs a successor soon**, too few guardians can sign and report
less than 80 percent used. Set up the next vault and rotate with `rotate plan --trigger full-history
--successor DIR` (section 10). Start at 80 percent. The move needs room for another payment,
and even a low reading cannot tell you whether it fits.

### A Hot spend

1. Plan. You give the address, the amount and a new folder. The address must be one of a sealed Hot
   destination, at an index up to `max_derivation_index`: take it from the wallet that receives the money.

   ```sh
   btc-policy-operator spend plan --sealed desk/vault/sealed --core 127.0.0.1:8332 \
       --core-auth desk/core.auth --destination bcrt1qqps5gledcxqagy8yn766ph4s7skkz3nm68j8t6 \
       --amount 30000000 --out desk/spend-1
   ```

   The command chooses the rest: the coins, the change back to the vault, the Escape over the same
   coins to the sealed escape wallet, and both fees from your Bitcoin Core's estimate and its relay
   floors. It prints the display of step 2, then what that display does not show, and last:

   ```text
   hot.psbt 651d43459352eafe5202f0f6edba2886acc23dbc37da03bdcc842d31298e8f9d
   escape.psbt 4da26dc44246c3f56a90f810edec7923c7a6088395538bb974f3012001ccf5b5
   request.json: btc-policy-verify validate SEALED request.json displays it; read that before signing
   hot_charge 30000281 of hot_max_per_tx 50000000
   window 100000000 sat per 172800 s on each guardian
   unsigned: the user key signs both before spend submit
   ```

   A guardian counts the output and the fee against its budget: `hot_charge`. Run guardians of this same
   release: an earlier one counts a byte more for a signature, and withholds an Escape that pays exactly its rate.

   The Escape must deliver `escape_coverage_pct` of every coin that the command knows, the ones it
   leaves out included. If it cannot, nothing is planned:

   | Report | What it means | What to do |
   | --- | --- | --- |
   | `the payment cannot be funded` | The coins do not hold the amount and its fee | Send less |
   | `no covering set exists` | The coins that one transaction can take are too small a part of the vault | Refresh the old coins, or wait for the height that the report gives for new coinbases |
   | `this search found no covering set` | The program tries a bounded number of sets, and none covers | The same, or try another amount |
   | `composition budget exhausted: …` | The vault has more coins or larger transactions than one plan may read | Refresh the old coins |
   | `vault coin unavailable`, `unsupported unconfirmed vault shape`, `unconfirmed vault authority not proved` | A coin of the vault is being spent by a transaction that this plan cannot build on | Send no new request. Check on your own what spends each coin of the vault |
   | `unconfirmed vault evidence inconsistent`, `unconfirmed vault view changed` | Bitcoin Core's answers do not fit together, or its tip kept moving | Repeat the command. If it goes on, check that Bitcoin Core |

   No refusal names a coin. Where one ends with `Send no new request until an independent check of the chain
   accounts for every coin of the vault`, do that first: a payment that you did not make may be under way.
   A plan writes its files after the whole report is out, so an attempt that was refused leaves no folder.

   While a payment of the vault is unconfirmed, the next plan always spends its change, and adds confirmed
   coins where the amount or the Escape needs them. While a payment over such change is unconfirmed, no other
   can be planned.

2. Read what will be signed, on the offline verifier.

   ```sh
   btc-policy-verify validate desk/vault/sealed desk/spend-1/request.json
   ```

   ```text
   vault f875a4fb5ac9fe742688a7d4fc98820be9d8de76d7cac6b9fb97dd8e7b81d57d authorization (caller hint; the sealed state is authority)
   primary hot-destination transaction: 281 sat fee, 30000000 sat leaving the vault, 1 input(s)
     output 0: 30000000 sat to bcrt1qqps5gledcxqagy8yn766ph4s7skkz3nm68j8t6
     output 1: 69999719 sat to bcrt1qyk55wgfm6m2td3akhude030nzyn84kh2fcse4wd2lj9g2qd7wkks9y880u (vault change)
   escape-destination transaction: 238 sat fee, 99999762 sat leaving the vault, 1 input(s)
     output 0: 99999762 sat to bcrt1qav5f26q0nvnkxyv53u7zs55d85yl982w2jhn3p
   ```

3. The user's signer signs `hot.psbt` and `escape.psbt` in place. A hardware signer does it as in
   [Signing with a device](#signing-with-a-device). Both are PSBTs in base64
   with the witness script, so a signer that holds the user key signs them as they are. On a
   test network the built-in test signer does it from a key file:

   ```sh
   btc-policy-operator test-sign --sealed desk/vault/sealed --key keys/user.key \
       --psbt desk/spend-1/hot.psbt --psbt desk/spend-1/escape.psbt
   ```

   Before it reads the key file it validates the pair as the offline validator does and prints
   that validator's display: the vault, then each transaction's fee, the amount leaving the
   vault and every output. Read it. Then it signs both in memory and rewrites the two files
   only when both have signed:

   ```text
   signed desk/spend-1/hot.psbt 651d43459352eafe5202f0f6edba2886acc23dbc37da03bdcc842d31298e8f9d
   signed desk/spend-1/escape.psbt 4da26dc44246c3f56a90f810edec7923c7a6088395538bb974f3012001ccf5b5
   ```

   The user key signs only a Spend pair or a Refresh, and a recovery key only a Recovery
   transaction or a backup challenge. A group that is none of these, or a PSBT with an input
   that is not the vault's, is refused before the key file is opened, and no file changes.

4. Submit. `--core` is your own Bitcoin Core again: the command asks it, and no guardian, whether the
   transaction was broadcast. `--valid-secs` is how long a guardian may act on the request. Give it at least
   the hold and `combine_slack_secs` together. A guardian refuses a request that lives longer than
   `max_commitment_age_secs` by its own clock, so stay a minute below that: 540 for the 600 of the example policy.
   `--watch-grace-secs` is how long the command goes on looking after the request has expired. Give it at least
   the longest `combine_slack_secs` of any guardian and 60 seconds more, the time between two looks: 240 with the
   default of 180. When the sealed configuration shows that it is shorter, the command says so before the PIN and goes on.

   ```sh
   btc-policy-operator spend submit --sealed desk/vault/sealed --key desk/coordinator.key \
       --hot desk/spend-1/hot.psbt --escape desk/spend-1/escape.psbt --core 127.0.0.1:8332 \
       --core-auth desk/core.auth --journal desk/journal --valid-secs 540 --watch-grace-secs 300 \
       --save desk/spend-1/signed.json
   ```

   The command checks both transactions and the user's signatures and prints the display of step 2 for what it
   is about to send. Read it, type `SPEND` and Enter, and at the next prompt the Normal PIN and Enter. The PIN
   is not echoed. Anything but the exact word `SPEND` ends the command with nothing sent.

   ```text
   Type SPEND to authorize:PIN:
   delivery may already have happened; terminating ingress/watch is NOT proof the transaction did not/will not broadcast; the change may already be spent; NEVER reissue without an independent chain check.
   node 0 accepted
   commitment_id 8c9fc96ad4a532ac2598947d42dc289a8f25eadb324b0dbf69f45390049c36ab
   delivery may already have happened; terminating ingress/watch is NOT proof the transaction did not/will not broadcast; the change may already be spent; NEVER reissue without an independent chain check.
   watching your own Bitcoin Core for the transaction
   ```

   The first warning is written before the first byte leaves. From there on, Ctrl-C, a crash or a lost
   connection proves nothing about the money. When the hold ends the guardians sign and broadcast the Hot
   transaction, and the command asks once a minute until your Bitcoin Core shows its change output.

   **What the end means.**

   | Report | Exit | What happened | What to do |
   | --- | --- | --- | --- |
   | `observed: …` | 0 | Your Bitcoin Core has the transaction. It may still be unconfirmed | Wait for its confirmations |
   | `DEFINITE NO DELIVERY: …`, then `no-delivery` | 1 | No guardian could be reached, or no time was left to reach one, and no byte of the request left | Repair the connection, or give more time, and submit again, with another name for `--save` |
   | `inconclusive: …` | 1 | The request and the grace ended and the transaction was not seen. It may be out all the same | Do not submit another spend. Follow "After an inconclusive end" |
   | `refused: the watch ended …` | 1 | Every guardian was reached and each one refused, and the transaction was not seen. When one of them gave no answer or one that is no refusal, the report is `inconclusive` | The same |
   | `refused: …`, before the first warning | 1 | The command stopped before it sent anything | Correct what it names |

   **After an inconclusive end**, or after a command that was stopped during its watch: a new spend over other
   coins could pay a second time. Run `pending` (section 7) to see whether guardians still hold the commitment.
   Then look for the transaction on a synced Bitcoin Core with
   `bitcoin-cli gettxout <hot txid> 1 true`, and in a block explorer or a node with `txindex` if that is empty,
   since the change may be spent already. A transaction that is nowhere can still come: a signed one stays valid
   for as long as its coins are unspent. `spend plan` chooses the coins itself, so it cannot promise that
   a new spend conflicts with the first one. Plan another only when the first has confirmed or one of its coins
   was spent by another transaction.

   `--save` keeps the signed pair and the request's expiry in a new file for a freeze. It never replaces a file.
   A command that stops before it sends anything, on a mistyped PIN for example, removes the file again, so the same
   command can be repeated. One that was killed at the PIN prompt leaves half a file. `freeze` calls that not a
   finished saved request: delete it, and give the two signed PSBTs to `spend submit`.

   **The record.** `--journal` is the authorization record. Before the request is sent one JSON line goes in:
   the commitment id, the transaction ids, the display, the time and, for a spend, the coins it takes. That is
   how `status`, `pending` and `watch` know a commitment as yours, and where you look up a transaction id after
   a crash. The record of a new desk is an empty file, which you make once: `(umask 077; : >> desk/journal)`.
   `status`, `pending` and `watch` refuse a path that does not exist, because a mistyped one would show every
   spend of your own as someone else's. Keep the file private. If it cannot be written nothing is sent. The line
   of a request that was refused or not delivered stays. Nothing protects the record from a coordinator that is
   already hostile: it shows a user key and a PIN that were stolen and used elsewhere, and not a takeover of this
   machine, whose remedy is the power switch.

   If the first guardian does not answer, the same signed request goes to the next one, and
   the reply says so: `node 1 accepted after no answer from [0]`. `no answer` is a guardian that
   could not be reached, did not prove its sealed key or gave no valid HTTP reply. A guardian that
   accepts under another commitment id, refuses, answers with an HTTP error or sends a reply that
   cannot be read counts as no acceptance: the next one is asked, and the report names it:
   `after HTTP 429 from [0]`. A guardian with several endpoints is asked over each in turn until it
   accepts or refuses. Each endpoint has 60 seconds within `--valid-secs`, so slow ones can use up the
   time of the ones after them, which are then listed as `no time left`. `--node N` chooses where to start, from 0.
   A refusal is given by its code alone and an HTTP error by its status alone. A status that no guardian
   uses is given as `an unexpected HTTP status`. When no guardian accepts, the line is
   `no guardian accepted after refusal BAD_PIN from [0] and refusal NONCE_REPLAYED from [1]; the request may
   have been delivered`, and the watch goes on all the same. A guardian that has seen the request's nonce,
   after an earlier attempt may have delivered it, ends the offer too: that attempt reached a guardian.

### Signing with a device

A device signs a planned file when the vault was made for hardware signers: the plan names the device's key in it. The device
reviews one transaction at a time. It does not know that a Spend needs an Escape, and it hides an output that it
takes for its own change. So two checks around it are yours.

**Before the device: the whole group.** Run the offline verifier on a machine that is not the coordinator's, with that machine's own
copy of the sealed set, and hand the device what the verifier passed, taken out of the request itself:

```sh
# In a new folder of your own, so that nobody changes the copy after the check.
cp desk/spend-1/request.json checked.json &&
    btc-policy-verify validate sealed checked.json &&
    jq -r .spend.spend checked.json > hot.psbt && jq -r .spend.escape checked.json > escape.psbt
```

For a Refresh the one member is `.refresh.refresh`. Do not sign the first file before the whole group has passed.
On the coordinator's machine the same command finds a mistake there, and nothing that a hostile machine wants to hide.

**On the device: two reviews for a Spend.**

| Review | Compare |
| --- | --- |
| The Hot | The destination and the amount with the payment you intend |
| The Escape | Its one destination with the escape address in your own written record. Make that record once, from the escape wallet and never from the coordinator: it is the address at index 0 of the sealed escape descriptor's first branch |
| Both, and a Refresh | Every output that the device calls its own, or shows as a second payment, with the vault's one address (`receive`) |

A Refresh is one review, of one output to the vault's address.

**If the Escape's review does not come, keep the signed Hot.** Nothing on the screen says that one is missing. Do not let the
signed file leave your side. If it may have left, that payment can still go out until one of its coins moves, even
after you gave it up: whoever holds the file can complete it with any Escape that you sign over the same coins,
before or after. So sign no other Escape over any of them, unless you still accept that payment, or to
[freeze](#the-freeze). A confirmed Refresh of one of the coins ends it.

The tool that drives the device must give back the partial signature alone and add no global extended public key. It must
not finalize the input: `spend submit`, `refresh submit` and `recover finalize` refuse such a file. The signed files go back
to the coordinator for `spend submit` or `refresh submit`.

These devices were **tested on a simulator**, driven by their vendors' host libraries. No real device was. On regtest vaults of
2-of-3 and 3-of-5 with live guardians each registered the policy and showed the vault's address. The BitBox02 and the Nano S Plus
signed a Hot, an Escape and a Refresh that the guardians took, and all three models signed a Recovery. The larger sizes were signed
for with a test script in the guardians' place.

| Device | Version | Largest vault signed for | Keys in one policy | What to know |
| --- | --- | --- | --- | --- |
| BitBox02 | Firmware 9.30.0 | 8-of-15 | 20 at most | Keeps the registration. Shows the vault's output as `This BitBox (same account)` and its address, and an output to another address of the policy's first branch in the same words. Its host library refuses the challenge of `backup challenge` ([section 9](#9-check-a-backup)) |
| Ledger Nano S Plus | Bitcoin app 2.5.1 | 6-of-11 | 15 at most | Keeps no registration: its tool stores a code (HMAC). Shows the vault's output as one more payment |
| Ledger Nano X | Bitcoin app 2.5.1 | 6-of-11, as a recovery key | 15 at most | The same |

The BitBox02 and the Nano S Plus signed files with an output to the policy's second branch and showed nothing of it. The offline
verifier and every guardian refuse such a file. None of the three shows the timelock in days, or that a transaction is an Escape or a Recovery. A device that does not show the destination and amount
of every output outside its own policy must not be used.

### What a Spend's display does not show

`spend plan` prints the lines that apply to its plan, and `btc-policy-operator spend --help` all of them.

1. Each coin is read individually at the same tip; the reads do not prove the coins were live
   together.
2. One pending parent only; a second pending parent and change of unconfirmed change are refused.
3. While a parent is pending, its change is required in the payment and the paired Escape, even
   when the confirmed coins alone would suffice. If the parent confirms, the signed pair stays
   valid. If it is replaced, evicted or conflicted, neither can confirm unless that exact change
   output becomes available again.
4. A bounded search can miss a covering set that exists. "This search found no covering set", "no
   covering set exists", an exhausted budget and "the payment cannot be funded" are different
   outcomes.
5. Mature confirmed coins left out and verified immature coinbases still count in the floor. The
   change counts once for the roots its parent spent. Coins left out can later be spent by a
   Spend, moved by an eligible refresh, or spent through Recovery after their timelock.
6. While the parent is unconfirmed, a node can assemble the payment only if it accepted the parent
   itself.
7. A deposit that confirms after signing can raise a node's floor and leave the Escape
   unreleasable.
8. If the change stays unavailable through the sweep window, the Escape misses it. Armed nodes
   still enter Lockdown, the payment can keep its slot and Hot booking, released shares stay
   usable if the exact input returns, and the wallet cannot broadcast the parent.
9. The watch reads only the payment's change. A null is inconclusive (parent gone, payment never
   appeared, another input spent, or the change already spent) and never permits reissue.
10. The payment carries one Escape at one signed fee, standalone or CPFP, and nothing raises that
    fee later. A CPFP Escape needs the escape wallet to build and submit its child before it can
    confirm.
11. A node can release an ordinary Hot share and still be unable to assemble. A full quorum can
    complete the exact signed transaction, and an exposed Hot booking is not refunded at
    collection.
12. A node's retained accounting can already set a higher floor than the wallet's at signing, with
    no later deposit, so a passing preview does not guarantee an emergency exit.
13. Unconfirmed deposits are outside the wallet's inventory and are never spent or counted until
    they confirm.
14. Refusals name no coin. Reconcile independently; an input record from an earlier Spend can
    help, and a refused attempt writes none.
15. A Spend is refused with the budget reason whenever more than 1 024 confirmed coins are at the
    vault address, whatever the amount. Anyone who knows the vault address can cause this, for
    example with 1 025 deposits of 546 sat (559 650 sat).
16. The pending parent is proved vault-authorized by user and quorum signatures, not proved to be
    one this coordinator requested.
17. After the parent confirms, a node may still count the parent's own Escape and withhold its
    share for a new Escape that leaves the former change out. A node stops counting that Escape
    only after the parent has at least ten confirmations at the node's own tip, and never if the
    node released a share of it; the wallet cannot see either condition, so no wait makes a new
    Escape certain to be released.
18. Nothing this program sends can replace a resident Hot payment or raise its fee.
19. While a payment over pending change is resident, the next Spend is refused; this lasts until
    the first parent confirms, or the first parent or that payment leaves the mempool, with no
    protocol time bound. During the Hold the payment is not resident and this does not apply.

### A Refresh

A Refresh moves the vault's coins back into the vault. It takes no PIN and no hold. A guardian refuses it for
a coin confirmed less than `refresh_min_interval_secs` ago: 30 days in the example policy, 60 seconds in the
drill. `refresh plan` takes every coin that is older than that by a margin of the same length, a day at most.
It makes batches of up to 24 coins, the oldest first, each with one output, and only counts the other coins.

```sh
btc-policy-operator refresh plan --sealed desk/vault/sealed --core 127.0.0.1:8332 \
    --core-auth desk/core.auth --out desk/refresh-1
btc-policy-verify validate desk/vault/sealed desk/refresh-1/batch-1/request.json
btc-policy-operator test-sign --sealed desk/vault/sealed --key keys/user.key --psbt desk/refresh-1/batch-1/refresh.psbt
btc-policy-operator refresh submit --sealed desk/vault/sealed --key desk/coordinator.key \
    --psbt desk/refresh-1/batch-1/refresh.psbt --core 127.0.0.1:8332 --core-auth desk/core.auth \
    --journal desk/journal --valid-secs 540 --watch-grace-secs 300
```

`refresh submit` displays, sends, watches and ends as a spend submission does, with no `SPEND` and no PIN.
Validate and sign each batch, and give `--psbt` once for each, in the order of their numbers. A batch goes
out only after the one before it was observed. The first that was not leaves the others `unsent`, and the exit
is 0 only when all were observed. `refresh plan` prints:

```text
batch-2/refresh.psbt <txid> 24 input(s), fee 19056 sat at 4 sat/vB
batch-3/refresh.psbt <txid> 3 input(s), fee 2572 sat at 4 sat/vB
batch-1 set aside: 24 coin(s), 13104 sat, earliest maturity at median time past 1798012345: its fee of 19056 sat is above a tenth of it
2 coin(s) held back
request.json: btc-policy-verify validate SEALED request.json displays it; read that before signing
unsigned: the user key signs each before refresh submit, which takes them in this order
```

With no coin old enough it prints `nothing is eligible for a refresh: N coin(s) held back`, writes nothing and
exits 0. A batch that no guardian would release, because its fee is above a tenth of its coins or its output is
dust, is set aside whole: its line gives the count and the sum of its coins and the time from which the recovery
keys alone can spend the first of them. The other batches keep their numbers and are written and usable. With
none left to write the exit is 1. Two warnings go to standard error: a batch set aside holds a coin past five
sixths of its recovery timelock, or `refresh_max_feerate` is below what your Bitcoin Core's mempool takes now.

`--out` names a folder that is not there yet, in one that is. Both commands check that before the scan, and a
write that fails takes away what its run made.

### The freeze

Two ways, with the same result. Either type the Duress PIN at `spend submit` in place of the
Normal one, or send a pair saved by `--save` again. `freeze` displays the pair and asks for `SPEND` and then for the
PIN in the same way. Type the Duress PIN:

```sh
btc-policy-operator freeze --sealed desk/vault/sealed --key desk/coordinator.key \
    --request desk/spend-1/signed.json --core 127.0.0.1:8332 --core-auth desk/core.auth \
    --journal desk/journal --watch-grace-secs 300
```

The output is the one a Normal PIN gets, line for line. The request goes out with the expiry it was saved
with, so it is the same commitment. A freeze goes out also while your own Bitcoin Core is down and its cookie
file is gone: the watch reads the file again at each look. When the report is `no-delivery` nothing was frozen, and
the saved spend may still be pending from its first submission and go out: repair the connection and send the freeze
again at once. After that expiry `freeze` refuses the file and sends nothing: give the
signed pair to `spend submit` under the Duress PIN, which makes a new request of it. The watch looks for the
Hot transaction here too. A freeze that worked therefore ends as `inconclusive` with exit 1. You need not wait
for that: once a guardian has accepted, Ctrl-C ends the watch and changes nothing, and `status` shows the
freeze. When the hold ends the guardians lock down instead
of releasing the Hot transaction, and the Escape leaves for the escape wallet. `status` then
reports it and exits 3:

```text
FROZEN: 5 guardians are locked down; only the Escape leaves the vault
```

A freeze is final. Every guardian stays locked down, and the vault's remaining coins leave
only by an Escape or by Recovery (section 10). No second start undoes it: a new guardian
process is a new key, and its start is refused (section 1).

The drill sends the freeze while the first submission is still in its hold. A freeze with a
pair whose coins have already moved is not exercised. To be sure of a freeze at any time,
keep a signed pair over the vault's current coins: plan and sign a small spend after every
spend and Refresh, do not submit it, and give it to `spend submit` under the Duress PIN when you need it.

## 6. The escape wallet

The escape wallet receives the Escape. When the Escape's own fee is too low to relay, the
guardians hand it to this wallet, which pays for it with a child transaction and submits both
to Bitcoin Core as one package. Run it on its own host, beside a Bitcoin Core wallet that
holds the keys of the sealed `escape_descriptor`.

**For test networks only.** This machine signs by itself, so it needs enough escape keys online to
spend. The keys of a vault with real money have to be where not even you can collect them alone, so
on mainnet the ceremony and the guardians refuse `escape_operator`. There an Escape has only its own
fee, fixed when `spend plan` writes the payment: the rate of that moment (the estimate, or what
Bitcoin Core's mempool asks if that is more), or the sealed `escape_feerate_floor` if it is higher.
So choose that floor at the ceremony for a worse market than today's. When fees are too high for the
vault's size, `spend plan` refuses the payment instead of writing an Escape that nobody would pay
for.

1. Before the ceremony, make the wallet's two secrets.

   ```sh
   btc-policy-operator escape-wallet init --out wallet
   ```

   ```text
   tls_pubkey_hex 78f5bae6a47fa3e6bb26afdcb14b8fd77ace21b6da849738bcc472130f5853c5
   credential.hex and tls-seed.hex written to wallet: the credential goes to each guardian over a private channel, the seed never leaves this machine
   ```

2. Give the coordinator the public part for `setup`. The
   `delivery_horizon_secs` must stay below `combine_slack_secs`: the defaults, 60 and 180, do.

   ```json
   "escape_operator": {"endpoint": "escape.example:8444", "recipient": 1,
                       "tls_pubkey_hex": "78f5bae6a47fa3e6bb26afdcb14b8fd77ace21b6da849738bcc472130f5853c5"}
   ```

   `recipient` is a number of your choice that names this wallet to the guardians. With a
   `127.0.0.1` endpoint leave `tls_pubkey_hex` out: loopback is served in plaintext.

3. Give the line in `wallet/credential.hex` to each guardian over a private channel.
   Start each guardian with `--escape-credential` and enter it on standard input after the Bitcoin Core credential.

4. After the seal, serve. `--package-feerate` is what parent and child pay together, in
   sat/vB. When the mempool minimum or the relay minimum of your Bitcoin Core is higher at an
   export, that is what they pay. `--max-child-fee` is the most the child may pay, in satoshis: an export whose child
   would need more at that feerate is refused before anything is submitted. The child pays for the
   Escape too, so leave room: a rise of 100 sat/vB on an Escape of 16 000 vB is 1 600 000 sat. On a routable
   endpoint only a guardian's node, whose certificate is bound to its sealed channel key, is
   served.

   ```sh
   btc-policy-operator escape-wallet serve --sealed desk/vault/sealed \
       --credential wallet/credential.hex --tls-seed wallet/tls-seed.hex \
       --core 127.0.0.1:8332 --core-auth wallet/core.auth --wallet escape --package-feerate 20 \
       --max-child-fee 50000
   ```

   ```text
   {"event":"serving","endpoint":"escape.example:8444","tls":true,"recipient":1}
   ```

   It does not start when every way to spend the `escape_descriptor` needs a time lock (`after` or
   `older`): the child it builds waits for none, so Bitcoin Core would never take it. The ceremony
   admits such a descriptor, so choose one with a way to spend at once if you want this export.

   It prints one line per event and keeps running. It serves up to 128 connections side by side, and keeps each
   request in locked memory, 1 MiB at most. Give the service `LimitMEMLOCK=128M` or more: with a low limit a few callers
   that stall can take all of it for ten seconds, and a guardian's export then waits for its next try.

   The wallet builds one child for each Escape, which spends every output that pays the escape wallet
   back to the address of the first one, and keeps it in memory: a guardian that exports the same
   Escape again gets the same child at the same fee. It gets a new child
   at a higher fee, within `--max-child-fee`, when that minimum asks for more than that child pays, or when Bitcoin Core says that the Escape pays less than the guardian
   stated. A new child also pays for its own relay when the old one is still in the mempool. To
   raise the fee, stop `escape-wallet serve` and start it again with a higher `--package-feerate`,
   and a higher `--max-child-fee` if the child needs it. The next export then gets a new child, which
   Bitcoin Core takes in place of the old one only if it pays enough more. Exports end at
   `combine_slack_secs` after the release time; after that, raise the fee from the escape wallet itself.

   | Event | Meaning |
   | --- | --- |
   | `session` with `"exported":false` | A caller opened a session and sent no parent, as a guardian does outside its export window. It has proved nothing, so nothing that it stated is told |
   | `package` with `parent` and `child` | Bitcoin Core took the Escape and its child as one package |
   | `refused` with `reason` | A caller failed the handshake, its certificate is not bound to a member's channel key, it failed the proof, the child would pay above `--max-child-fee`, or Bitcoin Core did not take the package |

`--listen HOST:PORT` binds another address than the sealed endpoint, for a host behind
address translation. [The exchange](node.md#escape-operator-export)

## 7. Status

```sh
btc-policy-operator status --sealed desk/vault/sealed --key desk/coordinator.key --journal desk/journal
```

```text
guardian 0 127.0.0.1:41840: serving, not locked down, heartbeat 1 s ago, descriptor wallet serving, vault coins at the tip, history: less than 50 percent used, pending 1
guardian 1 127.0.0.1:41841: serving, not locked down, heartbeat 1 s ago, descriptor wallet serving, vault coins at the tip, history: less than 50 percent used, pending 0
guardian 2 127.0.0.1:41842: serving, not locked down, heartbeat 1 s ago, descriptor wallet serving, vault coins at the tip, history: less than 50 percent used, pending 0
guardian 3 127.0.0.1:41843: serving, not locked down, heartbeat 1 s ago, descriptor wallet serving, vault coins at the tip, history: less than 50 percent used, pending 0
guardian 4 127.0.0.1:41844: serving, not locked down, heartbeat 1 s ago, descriptor wallet serving, vault coins at the tip, history: less than 50 percent used, pending 0
guardians lost 0 of 5; 2 more can be lost before quorum is gone
hot bound: each guardian releases at most 100000000 sat per 172800 s of its own window; across the federation one window releases at most 5 x 100000000 / 3 = 166666666 sat
hot bound with 1 guardian key(s) extracted: at most 4 x 100000000 / 2 = 200000000 sat per window
hot bound with 2 guardian key(s) extracted: at most 3 x 100000000 / 1 = 300000000 sat per window
status: ok
```

The last line is `status: ok` with exit 0, or `status: ATTENTION` with exit 3. Run it from a
timer and alert on any exit but 0.

Guardians on routable endpoints answer reads only to the coordinator key (`--key`) or to
their own read credential. A monitoring host without the coordinator key passes
`--bearers FILE`, with one line for each guardian: its index, a space and the 64 lowercase hexadecimal digits of its
credential. An empty line is skipped. Any other line, a guardian twice and an index that the vault does not have are
refused, and the line is not shown. Loopback guardians need neither and are sent neither.

After reading all guardians, `status` retries health reads once a second for every guardian that
answered without reporting readiness. New reads start within one shared 15-second window, and
reads already underway keep their usual timeout. Each guardian's last health read decides what
its line says.

| Line | Meaning | What to do |
| --- | --- | --- |
| `UNREACHABLE`, `UNREACHABLE (HTTP 401)`, `UNREACHABLE (an unexpected HTTP status)` | No answer on the guardian's endpoint, or it refused the read of its health. What its other two reads gave stands beside it. `(unreadable reply)` is a health answer without all its parts, or with a peer row that contradicts itself | Check the host and the network. If the process is gone, the guardian is lost: it does not start again |
| `heartbeat older than N s STALE`, `NO HEARTBEAT` | The guardian's deadline clock has not ticked for `--stale-secs` (60) | Treat it as lost until it ticks again |
| `LOCKED DOWN` | The guardian saw a freeze. It signs only an Escape | See `FROZEN` and `PARTIAL FREEZE` |
| `VAULT SCAN FALLBACK` | The guardian's descriptor wallet is not serving: its Core has no wallet support, a wallet read failed and a rebuild is pending, Core does not answer, or a coin of the wallet is locked, so it follows new blocks one at a time | It still protects the vault. Check that the guardian's Core runs with wallet support and that `listlockunspent` on that wallet is empty; the guardian rebuilds its wallet by itself |
| `vault coins at the tip` | The chain prerequisite for Automatic Escape holds | Nothing |
| `VAULT COINS STILL CATCHING UP: AUTOMATIC ESCAPE UNAVAILABLE` | The guardian still lacks a cache at its Core's tip after the rechecks | Check that the guardian's Core runs and answers |
| `SCANNING N%: AUTOMATIC ESCAPE UNAVAILABLE until the scan ends` | The guardian is scanning its Core for the vault's coins | Wait, for hours if need be. Do not fund the vault and do not count on this guardian for an Escape until it ends |
| `SCAN STALLED…: AUTOMATIC ESCAPE UNAVAILABLE` | The scan has not advanced for ten minutes, or Core ended it without a result. The guardian keeps trying | Check that the guardian's Core runs, answers and has disk bandwidth |
| `NEVER SYNCED: AUTOMATIC ESCAPE UNAVAILABLE` | The guardian has no view of the vault's coins and no scan runs | Normal for a moment after a start. If it stays, check the guardian's Core |
| `VAULT CHAIN SYNC NOT REPORTED…` | The guardian's chain readiness report is absent or invalid | Compare the versions of the guardian and of this desk |
| `VAULT SOURCE UNKNOWN` | The health reply lacks the wallet-source flag | Check that the guardian and operator use the same wire revision |
| `PENDING UNREAD (…)`, `EVENTS UNREAD (…)` | The guardian refused or failed this read, so its pending spends or its alerts are unknown. `unreadable reply` is an answer that is not whole or not well formed. `watch` judges the alerts by the same test, at its level `alerts not read` | Check the credential this desk reads with (`--key` or `--bearers`), then run `status` again. An unread guardian is never counted as clean |
| `pending more than 512` | The guardian lists more commitments than a guardian holds in normal use. The number is its own choice, so it is not printed | Compare it with the others by `pending`, and find out why. Do not trust it until you know |
| `heartbeat older than 512 s` | The guardian's deadline clock has not ticked for more than 512 seconds, and `--stale-secs` allows still more. The age is the guardian's own choice, so no larger one is printed | Check the guardian |
| `pending unreadable: POISONED` | The guardian met a fault it does not recover from | Count it as lost |
| `ALERTS […]` | What the guardian reported: `RECOVERY_PATH_SPEND` (a vault coin left by the recovery branch), `UNRECOGNIZED_SPEND` (a vault coin left by a transaction this guardian did not accept) or `CHANNEL_FRESHNESS_REJECT` (a peer sent a stale message). `UNKNOWN` is an alert of no kind this program knows: a guardian's own text is never printed. Each kind is given once, however many there are | For the first two, find out who moved the coin: nobody should have. For the third, check that peer's clock. For `UNKNOWN`, inspect that guardian |
| `history: 80 percent or more used`, `history: 95 percent or more used`, `history: not reported` | How much of its room for requests this guardian has used, or that it gives no usable figure. Below 80 percent the line stands there too and asks for nothing | See "A vault has room for a limited number of payments and Refreshes" in section 5 |
| `DELIVERY FAILING to members […]` | It cannot reach those guardians | Check the links between them |
| `guardians lost 1 of 5; 1 more can be lost before quorum is gone` | One loss of the two the vault survives is spent | Plan the retirement of the vault (section 10) |
| `guardians lost 2 of 5: quorum holds with none to spare; one more loss leaves Recovery as the only exit` | The next loss stops every spend | Retire the vault now, while a spend still gets three signers |
| `QUORUM LOST: …` | Fewer than three guardians can sign | Recovery (section 8). Nothing else moves the coins |
| `The vault needs a successor soon.` | A guardian is at 80 percent or more, and fewer than three that can sign are below it | Set up the next vault and rotate with `rotate plan --trigger full-history` (section 10) |
| `FROZEN: …` | Three or more guardians are locked down | Expected after a freeze. The Escape leaves; see section 6 |
| `PARTIAL FREEZE: …` | Some guardians locked down, and three others still sign Hot spends | A freeze did not reach everyone. Send the freeze again, starting at a guardian that is not locked down (`--node N`) |
| `SPLIT FREEZE: …` | Fewer than three guardians are locked down and fewer than three are not: no Hot spend gets three signers, and the Escape gets three only when the freeze reaches more guardians | Send the freeze again, starting at a guardian that is not locked down (`--node N`). If it cannot reach three, Recovery (section 8) |
| `PENDING NOT SUBMITTED HERE: N at guardians […]` | Commitments this journal does not hold, and the guardians that hold them. `pending` compares the guardians | Someone else holds the coordinator key and a PIN. Freeze, then find out who |

**The spending bound.** `hot_max_per_window` limits each guardian's own window. A spend
counts against three guardians' windows, so five guardians together release up to
`5 × hot_max_per_window / 3` in one window, and more once guardian keys are extracted. The
`hot bound` lines state the proved numbers for this vault. Size `hot_max_per_window` with the
first of them in mind, not the configured value alone.

### Pending

`pending` shows what every guardian holds, guardian by guardian, and compares it with the record:

```sh
btc-policy-operator pending --sealed desk/vault/sealed --key desk/coordinator.key --journal desk/journal
```

```text
node 0: pending 1
  8c9fc96ad4a532ac2598947d42dc289a8f25eadb324b0dbf69f45390049c36ab
node 1: pending 0
…
8c9fc96ad4a532ac2598947d42dc289a8f25eadb324b0dbf69f45390049c36ab: DIVERGENT: at nodes [0], not at nodes [1, 2, 3, 4]
```

A commitment is `agreed across all 5` or `DIVERGENT`. Divergence that lasts longer than a relay takes, a few
seconds, means the guardians do not see the same requests: check the links between them. `UNRECOGNIZED` is a commitment
this record does not hold. A guardian chooses what it lists and could write a PIN it received into an id, so such an id
is not printed. It gets a name instead, `unrecognized 1`, `unrecognized 2` and so on, and one name is the same commitment
at every guardian:

```text
node 0: pending 1
  unrecognized 1
node 1: pending 0
…
unrecognized 1: DIVERGENT: at nodes [0], not at nodes [1, 2, 3, 4]; UNRECOGNIZED: not in this record
```

The names hold for one run: another run can give another commitment the same name. At most 512 get one, and a guardian
that lists more than 512 gives none itself. `not every unrecognized one is shown` stands beside a guardian that lists
others.

**A pending id cannot say which coins it spends. Do not guess, and do not send a new spend to find out.** The remedy
is a freeze with the Duress PIN, which needs no knowledge of the coins.

### Watch

`watch` is `status` on a timer that remembers. Each poll reads every guardian's `/healthz`,
`/pending` and `/events` with the same credentials as `status`, compares what is pending with
the journal, and turns what changed into alerts. Every alert raised or cleared is one JSON line
on standard output and, with `--log`, appended to that file. A raised alert also runs the
`--on-alert` program.

```sh
btc-policy-operator watch --sealed desk/vault/sealed --key desk/coordinator.key --journal desk/journal \
    --interval 30 --log desk/watch.jsonl --on-alert /usr/local/bin/page-the-operator
```

```text
{"at":1797011245,"class":"GUARDIAN_UNREACHABLE_OR_STALE","state":"raised","key":"guardian 2","level":"unreachable","summary":"guardian 2 10.77.0.12:7001: unreachable; it cannot sign until it answers with a fresh heartbeat","guardian":2,"endpoint":"10.77.0.12:7001"}
{"at":1797011245,"class":"QUORUM_LOSSES_REDUCED","state":"raised","key":"federation","level":"1 lost","summary":"guardians lost 1 of 5; 1 more can be lost before quorum is gone","lost":1,"live":4,"threshold":3,"guardians":[2]}
watch: poll 7: 4 of 5 guardians can sign, 2 alert(s) active
```

| Class | Raised when | Key |
| --- | --- | --- |
| `GUARDIAN_UNREACHABLE_OR_STALE` | A guardian does not answer, refuses the read, is not serving or poisoned, or its heartbeat is older than `--stale-secs` (60). The level says which. At the level `alerts not read` it answers and still counts as able to sign, but its `/events` answer could not be read whole, so you hear of no spend from it | `guardian N` |
| `QUORUM_LOSSES_REDUCED` | Fewer than five guardians can sign. The level is `1 lost`, `2 lost` or `quorum lost`, and a change of level is raised again | `federation` |
| `LOCKED_DOWN` | A guardian reports `locked_down`. The latch is permanent, so the alert stays raised while that guardian does not answer | `guardian N` |
| `AUTOMATIC_ESCAPE_UNAVAILABLE` | An answering guardian lacks chain readiness after the same rechecks as `status`. The level is its chain state or `not reported`. A change in level raises it again. It keeps its last level while unreachable and clears when the guardian reports readiness | `guardian N` |
| `HISTORY_NEARLY_FULL` | An answering guardian reports 80 percent or more, 95 percent or more, or no usable history figure. A change of level raises it again. It keeps its last level while unreachable and clears when the guardian reports less than 80 percent used | `guardian N` |
| `PEER_DELIVERY_FAILING` | A guardian gave up a delivery to a peer and has had no reply from it since. Clears when the guardian reports a reply, and stays while it does not answer. Loopback guardians report no links | `guardian N peer M` |
| `CHANNEL_FRESHNESS_REJECT_BURST` | A guardian refused `--burst` (3) or more stale channel messages within `--burst-secs` (300) of this run. What it had refused before the first read of the run is only a baseline and raises nothing | `guardian N` |
| `RECOVERY_PATH_SPEND` | Event. A guardian reports a vault coin spent by the recovery branch that this watch had not told from it. Also when the journal holds the transaction | `guardian N` |
| `UNRECOGNIZED_SPEND` | Event. A guardian reports a vault coin spent by a transaction it did not accept, and the journal does not hold that transaction id | `guardian N` |
| `EVENT_GAP` | Event. A guardian's alert queue, which holds 1024, dropped alerts before this watch read them, or its count of alerts went back | `guardian N` |
| `UNREQUESTED_PENDING_COMMITMENT` | A guardian holds a commitment that is not in the journal. Raised again whenever that guardian lists one more that its last answer did not have, since that can be a second theft. The line does not say how many. Freeze before the Hold ends; `pending` compares the guardians | `guardian N` |

An event is raised once and never cleared. A failed pending read leaves that guardian's last pending
observation in place. A successful read or a matching journal entry can clear an unrequested commitment.

The level of a spend says how many guardians report the same one now: `reported by 4 of 5`, or `reported by 1 to 4 of 5`
when a line stands for several spends that differ in it. A line is the word of the guardians. One of them alone can
invent a spend, and can keep one to itself. No line names a transaction: your own Bitcoin Core decides.

**What to do.**

| Class | Response |
| --- | --- |
| `RECOVERY_PATH_SPEND` | Look at once at the vault's coins with your own Bitcoin Core. If one left and you did not run Recovery, two recovery keys are stolen: refresh every remaining coin now (section 5), which starts its timelock again, then retire the vault (section 10). If none left, find out why the guardian says so |
| `UNRECOGNIZED_SPEND` | The same look. If a coin left by a transaction that is not yours, treat it as a theft: someone holds enough keys to spend. Freeze (section 5), then find out which keys. If the transaction is yours and was sent from another desk or journal, compare the two journals. If none left, inspect the guardian that says so |
| `EVENT_GAP` | A spend can be among the lost alerts and no later line will tell it: compare the vault's coins with what you spent, with your own Bitcoin Core. Then find out why. Either no watch ran for a long time, or the guardian lists far more than an honest one |
| `HISTORY_NEARLY_FULL` | Run `status`. If it says `The vault needs a successor soon.`, set up the next vault now and rotate with `rotate plan --trigger full-history --successor DIR` (section 10). Otherwise enough guardians still have room: look again after the next payments. At `not reported`, compare the versions of that guardian and of this desk |
| `PEER_DELIVERY_FAILING` | Check both hosts and the network between them. Two guardians that cannot reach each other may not see the same requests, and a freeze may not reach both. From inside the federation this is the only sign of a partition, so do not leave it |
| `GUARDIAN_UNREACHABLE_OR_STALE` at `alerts not read` | Run `status`. Check the credential of this desk, and the versions of the guardian and of this desk. Until it clears, look at the vault's coins yourself |

**What this cannot show.** The watch asks and the guardians answer: nothing is sent to you while no watch runs, and
whoever controls this machine can silence it. A theft with stolen recovery keys comes with no other sign, so run a second
watch on another machine, with its own read credentials, if that matters to you. Without this journal it raises your own
pending spends too. When the `--on-alert` program is down
the lines are still written, with a `hook-failed` line for each: read the log, and test the program regularly.

A line's `state` is `raised`, `cleared` when the condition is gone, or `hook-failed` when the
program exited non-zero, did not start or ran past `--hook-secs` (10) and was killed. The
program runs directly with two arguments, the class and the line. Its environment contains
only `BTC_POLICY_ALERT_CLASS`, `BTC_POLICY_ALERT_SUMMARY` and `BTC_POLICY_ALERT_JSON`. Give
the hook an absolute path and use absolute paths for any programs it starts. At the timeout,
watch kills the hook's process group and waits for the hook to end. The hook's standard input is empty and
its output is discarded, so nothing it prints reaches watch's own output. Nothing in a line is a credential. The lines name
guardians, their sealed endpoints and how many guardians are lost, and never a text, an id, a number or the length
of a list that a guardian chose: a hostile guardian that received a PIN could write it there.

**The files beside the journal.** With `--journal desk/journal` the watch keeps, in
`desk/journal.<first 16 characters of the manifest hash>.watch`, the last alert count of each guardian and the SHA-256 of
each spend it has told. A guardian chooses that count, so the file is readable by you alone and no output prints it. It is
written after the lines and the hooks of each poll: a watch that is killed before that tells the same events again, and
loses none that the guardians still list. If the file itself cannot be replaced, standard error says so and the watch goes on.

**When a line cannot be written.** One of the two outputs is enough, if somebody reads it or it is kept: `/dev/null`
takes every line, so with it as standard output only the log counts. If the disk of the log is full or the reader of
standard output is gone, standard error says so once, the other output has every line, and the watch goes on. If neither
took a line, nobody can hear the watch: it finishes the lines and the hooks of that poll, leaves its file as it was, says so
on standard error and exits 1. The next run tells the events of that poll again, an `EVENT_GAP` if a guardian dropped one
meanwhile, and the conditions that still hold. A reject burst is not among them, because a run starts it from a new baseline.
So let whatever starts the watch tell you of an exit 1, and restart the watch only with an output that works.

The file with `.lock` after that name keeps a second watch out while one runs. Leave it where it is. The watch refuses to
start on a file that is damaged, belongs to another vault or can be read by another user, and with a `--log` that names
the journal or one of these files. If the file is lost or you move a damaged one away, the next run tells again every
spend that the guardians still list. Without `--journal` there is no file, every run does that, and no spend is recognized
as yours.

**A watch that a timer starts.** Give it `--once --journal`, so that each run tells only what is new. Conditions are not
kept between runs: one that still holds is raised by each run. A run of one poll never raises
`CHANNEL_FRESHNESS_REJECT_BURST`, and neither does an `--interval` longer than `--burst-secs`. Prefer one watch that keeps
running, and let the timer check that it does.

`--once` polls once and `--count N` polls `N` times; without either, `watch` runs until it is
stopped. A run that ends exits 0 when it raised no alert and 3 when it raised one, unless a line that neither output
took ended it with 1. A run without an alert also exits 1 when standard output did not take its last line. A file
`--log` cannot append to is refused before the first poll, and so is a `--journal` that does not exist. A last line that an earlier run left broken in the log is ended first. A journal
that cannot be read later is told on standard error, once until it can be read again. The watch goes on with what it last
read of it.

## 8. Recovery

Recovery moves every coin with two of the three cold keys and no guardian. It needs the operator's own
Bitcoin Core and the sealed folder, or with `--backup` in place of `--sealed` its `descriptor-backup.json`
alone, which names the descriptor and the network. Both `recover` commands hold that file to its two
members, and to the manifest where there is one, before they contact Bitcoin Core: they refuse it the way
`backup verify` does (section 9). Each coin can move once the chain's median time past is
`(recovery_timelock − 4194304) × 512` seconds beyond the median time past of the block before the coin's own.

1. Plan, to an address of your own.

   ```sh
   btc-policy-operator recover plan --sealed desk/vault/sealed --core 127.0.0.1:8332 \
       --core-auth desk/core.auth --to bcrt1qq969fyga46mr3aefyvsyrd6umfg4zpzpkm65qt \
       --out desk/recovery.psbt
   ```

   The report of every coin comes first, whatever follows it:

   ```text
   tip height 131, median time past 1798495680
   coin 651d43459352eafe5202f0f6edba2886acc23dbc37da03bdcc842d31298e8f9d:1 69999719 sat: spendable at median time past 1798495429, 0 s left, reached at the tip's 1798495680; confirmed at height 120
   earliest maturity at median time past 1798495429
   recovery 20c8f977f4de231ff418f2bb1072b33f4514fd5c463266c3d1f2337845b9788e version 2 sequence 4194305 on 1 input(s), 69998714 sat to bcrt1qq969fyga46mr3aefyvsyrd6umfg4zpzpkm65qt
   fee 1005 sat, 5.00 sat/vB over 201 vB, 0.00% of the coins spent, from the backend's estimate
   unsigned: two of the three recovery keys sign it before recover finalize
   ```

   The fee rate is the higher of your Bitcoin Core's estimate, if it has one, and its floors. `--fee SATS`
   sets the whole fee instead. A fee above a tenth of the coins, or below what that Bitcoin Core's mempool takes now, is a
   warning and not a refusal: read that line before anyone signs.

   A Bitcoin Core with `-blocksonly` always fails the call `estimatesmartfee`. Over one, `recover plan` needs `--fee`, and
   warns that the floors of its mempool are unknown; `recover finalize` goes on, and compares the
   fee with no floor. `spend plan` and `refresh plan` refuse, and name the call.

   A plan spends every coin and never leaves one out by itself. If it cannot, it writes nothing, and the
   refusal ends with the coins that can be recovered now:

   ```text
   refused: 1 of 2 coin(s) cannot move yet; the report says when each can. These can be recovered now: --coin 651d43459352eafe5202f0f6edba2886acc23dbc37da03bdcc842d31298e8f9d:1
   ```

   Give those arguments to the same command to recover these coins alone, or wait for the others. The same
   happens when there are more coins than one transaction takes: recover them in parts.

2. Two cold key holders check the file, each on a machine of their own, and then sign it one after the other. No
   guardian takes part in a Recovery, so nobody else can stop a wrong one, and a device's screen hides an output to its own
   policy. You, the Operator, name to each holder over another channel the destination and the highest fee, which you do not
   take from the coordinator's display. The holder reads every output out of the file, with their own Bitcoin Core:

   ```sh
   bitcoin-cli decodepsbt "$(cat recovery.psbt)" | jq '.tx | {vin: [.vin[] | {txid, vout}], vout: [.vout[] | {value, address: .scriptPubKey.address}]}'
   bitcoin-cli gettxout TXID VOUT
   ```

   The second command runs once for each input. The holder signs only when all of this holds:

   - every input is a coin of the vault's address, by their own Bitcoin Core, and that address is the one of the descriptor backup they hold;
   - every output pays the named destination, and there is no other output;
   - the fee, the inputs' values from `gettxout` less the outputs, is no higher than the one named to them. A holder to whom no highest fee was named refuses.

   The file may already carry the other holder's signature, and names all three recovery keys. Neither is a
   reason to refuse it. With a device, the holder needs `wallet-policy.json`, [registers it and compares the
   address](#register-the-vault-on-each-device) if that is not done yet, and then sees one review: the amount
   it shows and the fee must add up to the inputs' value. The device's tool must not finalize the file.

   On a test network the built-in signer does the signing:

   ```sh
   btc-policy-operator test-sign --sealed desk/vault/sealed --key keys/cold-0.key --psbt desk/recovery.psbt
   btc-policy-operator test-sign --sealed desk/vault/sealed --key keys/cold-2.key --psbt desk/recovery.psbt
   ```

   Each prints the Recovery transaction's fee and outputs before it opens the key, then
   `signed desk/recovery.psbt 20c8f977f4de231ff418f2bb1072b33f4514fd5c463266c3d1f2337845b9788e`.
   The signer checks that the PSBT is this vault's Recovery shape. It cannot know the destination and the highest fee
   that were named, so the holder compares them before running it.

3. Check it. Without `--broadcast yes` nothing is sent. `--out` is a new file for the final transaction.

   ```sh
   btc-policy-operator recover finalize --sealed desk/vault/sealed --core 127.0.0.1:8332 \
       --core-auth desk/core.auth --psbt desk/recovery.psbt --out desk/recovery-1.hex
   ```

   With one signature:

   ```text
   refused: input 0 carries 1 valid recovery signature(s); Recovery needs 2
   ```

   With two:

   ```text
   recovery 20c8f977f4de231ff418f2bb1072b33f4514fd5c463266c3d1f2337845b9788e: two cold signatures on each of 1 input(s)
   coin 651d43459352eafe5202f0f6edba2886acc23dbc37da03bdcc842d31298e8f9d:1 69999719 sat: spendable at median time past 1798495429, 0 s left, reached at the tip's 1798495680; confirmed at height 120
   fee 1005 sat, 5.00 sat/vB over 201 vB, 0.00% of the coins spent
   accepted by Bitcoin Core's mempool test; not sent without --broadcast yes
   ```

4. Send it: the same command with `--broadcast yes` and another new `--out`. The last line becomes
   `broadcast 20c8f977f4de231ff418f2bb1072b33f4514fd5c463266c3d1f2337845b9788e`. If a run ends without that
   line, the transaction may still be out. Repeat the command with a new `--out`: it looks for this
   transaction first, says `Bitcoin Core's mempool holds it already` or that it is in the chain, and sends nothing.

The signatures do not expire. A coin that moves after the plan, by a spend or a Refresh, needs a new plan.

For a vault made for hardware signers, `recover plan --backup` names the recovery keys only with
`--wallet-policy wallet-policy.json`, which it checks against the descriptor backup. If the file is damaged,
leave the flag out: the transaction is the same, for a signer that does not need to find its key in the file. A device needs it.

## 9. Check a backup

What must survive is small: the sealed folder (public), two of the three cold keys (with
their holders), and enough of the escape wallet's keys to spend from it (with theirs). A guardian keeps no
backup: its key lives in its process alone (section 1). Run this check after the seal and before the first deposit,
and again whenever a copy is moved.

1. Keep the sealed folder encrypted at rest with `age`, an existing file encryption tool
   that this repository does not ship. The folder holds no secret, and it names the vault's
   coins.

   ```sh
   tar -C desk/vault -cf - sealed | age -p -o vault-backup.tar.age
   ```

2. Restore the copy into a private directory for the offline check.

   ```sh
   mkdir -m 700 desk/restore
   age -d vault-backup.tar.age | tar -C desk/restore -xf -
   ```

3. Prove the cold keys and the escape keys without bringing them here. Make the two challenges. Two cold key
   holders sign the first as they would sign a Recovery. The holders of the escape keys sign the second, one after the
   other, as many as it takes to spend. Each challenge spends a coin that does not exist.

   Before signing either one, each holder sees on a machine of their own that its one input is output 0 of its
   transaction, states **1000 sats** and has no `non_witness_utxo` (a signer would take the amount from there), that
   its one output is **546 sats** (`bitcoin-cli decodepsbt "$(cat FILE)"` shows both), and that `bitcoin-cli gettxout
   TXID 0 false` finds nothing for the input. Anything else is no challenge: refuse it. An empty answer alone is not
   enough, because the coin of a transaction that is not sent yet is not there either. A signature over 1000 sats fits
   no coin of another amount.

   ```sh
   btc-policy-operator backup challenge --sealed desk/restore/sealed --out desk/challenge.psbt \
       --escape-out desk/escape-challenge.psbt
   ```

   ```text
   challenge 8de3aed8452ce1883f7b557a5bb5ed4271360714b8c9213dd1b4782a2cac6a11 made at 1797604715: two recovery keys sign desk/challenge.psbt, then backup verify --cold-proof desk/challenge.psbt
   escape challenge 88e00543d93e5f7a438548b70e9de58eadce85194dfbebe1184bfe8727ee63d5 made at 1797604715: as many escape keys as it takes to spend sign desk/escape-challenge.psbt, then backup verify --escape-proof desk/escape-challenge.psbt
   ```

   The escape challenge names every escape key with its path, and carries the script and the amount. A key in a
   Bitcoin Core wallet of its own signs it with
   `bitcoin-cli -rpcwallet=NAME walletprocesspsbt "$(cat desk/escape-challenge.psbt)" true ALL true false`: save the
   `psbt` of the answer in the file, and give that to the next holder. `--escape-out` refuses an escape descriptor that is
   not `wsh`, for which no challenge exists.

   A BitBox02 cannot sign it: the challenge spends a coin of no transaction, and that device's host library wants the
   whole previous transaction. Prove such a cold key with a Recovery on `signet`
   ([section 11](#11-mainnet)), or use holders with other devices here. An escape key on such a device cannot sign the
   escape challenge either: show that the device signs for this form of wallet with a spend from an escape wallet on
   `signet` once its lock has passed. That does not show that it holds the key of this vault.

4. Verify. `--expect-generation` is the manifest hash everyone confirmed at the seal.
   The step needs no Bitcoin Core, no network and no private key: the restored folder and the two signed
   challenges are enough.

   ```sh
   btc-policy-operator backup verify desk/restore/sealed \
       --expect-generation ef2d68818dc886457cd346f9f2ac97327fef932a8e85158f6e268be9232a14b7 \
       --cold-proof desk/challenge.psbt --escape-proof desk/escape-challenge.psbt
   ```

   ```text
   ok: 7 files match backup-index.json, generation ef2d68818dc886457cd346f9f2ac97327fef932a8e85158f6e268be9232a14b7
   ok: the public artifacts verify as one 3-of-5 vault on network regtest
   ok: descriptor-backup.json names the vault_descriptor and network regtest
   ok: configuration.toml is public and matches the manifest, and the escape and Hot descriptors derive
   no wallet policy file: this set has no wallet-policy.json. If the ceremony took wallet_policy, this copy lost the file and its index entry: restore both from another copy
   ok: recovery keys at positions [0, 1] signed a challenge made 0 s ago
   ok: the escape keys [a8ae86ae, c57c4f49] signed a challenge made 0 s ago, and together they can spend once the wallet's lock has passed
   backup: verified
   ```

   Compare each proof transaction id with the one printed by `backup challenge`. A signer may
   return a proof without its witness script. The verifier derives it from the sealed descriptor.
   The escape line names each key that signed by its master fingerprint. Compare them with your own record of who
   holds which key. Keys 1 and 2 prove nothing about key 3, so let another pair sign the next time.

   A set cannot show that it lost its wallet policy file. If the vault was made for hardware signers, the
   fifth line must be `ok: wallet-policy.json is this vault's wallet policy, for the devices that sign with it`.
   If it is not, restore the set from another copy. Keep that file with the descriptor backup beside each recovery
   key: without it no device can sign a Recovery. Keep a complete copy of the public set with each recovery holder. The wallet policy
   names every participating device and account, so limit who receives it.

   Only `backup: verified` with exit 0 is a verified backup. Without `--cold-proof` or
   `--escape-proof` the unrun checks are listed as `NOT CHECKED`, the last line is
   `backup: INCOMPLETE, the public set verifies and the checks above were not run`, and the
   exit status is 3. A challenge older than a day is refused: `--max-age-secs` changes that.

5. Remove `desk/restore`.

A failed check exits 1 and names the file and the fix:

| Refusal | Fix |
| --- | --- |
| `<file>: missing from the backup` | Restore it from another copy of the same generation |
| `<file>: not a regular file` | Put the file itself in place of the link, folder or named pipe, from another copy of the same generation |
| `<file>: altered or truncated: its SHA-256 is not the one backup-index.json records` | Restore it from another copy of the same generation |
| `backup-index.json: it records generation …, but the manifest hashes to …: two generations are mixed` | Restore every file from one generation |
| `<file>: not part of the sealed set` | Keep only the sealed files in the backup folder |
| `manifest.json: this backup is generation …, not the expected …` | Find the backup of the vault that is funded |
| `descriptor-backup.json: it names no network` | Restore it from a copy of this generation |
| `descriptor-backup.json: it names the descriptor under the retired member descriptor, and OPS-23 requires vault_descriptor` | Write the file again with the members `vault_descriptor` (the text of `descriptor.txt`) and `network`, then record its new SHA-256 in `backup-index.json`. `recover plan` and `recover finalize` refuse it too |
| `descriptor-backup.json: it has the member …` or `its vault_descriptor is not the manifest's` | Restore it from a copy of this generation |
| `<file>: N of the recovery branch's three keys signed the challenge; two must` | The cold keys in hand are not this vault's, or one did not sign. Find the right ones before relying on Recovery |
| `<file>: the challenge is older than … s` | Make a fresh challenge and sign it again |
| `<file>: the escape keys that signed the challenge are […], and they cannot spend from the escape wallet` | Get the missing signature. If a key did sign and is not named, it is not a key of the sealed escape descriptor: find the right one before you rely on it |
| `<file>: not an escape challenge of this vault` or `its input states another coin than an escape challenge` | The file was changed, or belongs to another vault. Make a new one with `backup challenge --escape-out` and sign that |
| `configuration.toml: configuration is not the canonical text for this vault` | Restore the original configuration from a copy of this generation |
| `configuration.toml: unknown TOML table` after adding a credential | Restore the original configuration and replace the exposed credential |
| `<file>: larger than the … bytes MAN-33 allows` | It is not the file the ceremony wrote. Restore it from another copy of the same generation |
| `wallet-policy.json: wallet-policy:…: it is not the wallet policy of this vault` or `independence:…` | Do not register it on a device. Restore the set from another copy of the same generation |
| `wallet-policy.json: missing from the sealed set`, `wallet-policy.json: backup-index.json does not name it` or `backup-index:…`, from a command that names the signers' keys | The set lost the file or its entry, or the index is damaged. Restore the set from another copy of the same generation. `btc-policy-verify verify` refuses such a set too, and `recover plan` goes on unless the index names a file that is gone |
| `backup-index.json: it has the member …`, `lists …, which is no other file of the sealed set` or `does not list …` | Copy the complete sealed folder again |

## 10. Retire a vault

This protocol revision has no transaction that moves a vault to its successor. Three routes
exist, and `retire plan` states them with their cost before any coin moves. [`rotate`](#rotate) takes you through the
whole move and keeps an audit record of it. The plan reads
the sealed set alone. It does not ask the guardians, so run `status` first: routes 1 and 2
need three guardians that can sign.

```sh
btc-policy-operator retire plan --sealed desk/vault/sealed --balance 69989719 \
    --record desk/retire-record.json
```

```text
Routes that exist for this vault (protocol revision 5 has no migration transaction):
1. Hot spends within the sealed budget. Each needs the Normal PIN and 3 guardians that are not locked down,
   pays only the 1 sealed Hot destination(s), and is capped at 50000000 sat a spend
   and 100000000 sat per 172800 s on each guardian. The vault stays alive.
   69989719 sat needs 2 spend(s) or more over 1 window(s) or more: at least 0 s, plus the hold of each spend and its fee
2. The Escape: every coin at once to the sealed escape wallet. It needs the Duress PIN and 3 live
   guardians, delivers at least 95% of each spent coin, and is terminal: every guardian
   locks down for good. Cost: the Escape fee, the federation itself, and a new ceremony for
   whatever comes next.
3. Recovery: two of the three cold recovery keys and no guardian. Each coin can move 512 s
   (0 days) of median time past after it confirmed. Cost: the wait, the fee, and a public
   spend that every guardian reports as a recovery-path spend.
No route moves the whole vault and leaves it in use.
Below 3 guardians that can sign, route 3 is the only one left: with 5 guardians, the vault survives
2 losses. A guardian that stops takes its key with it. A replacement cannot endorse the old configuration.
no successor given: --successor DIR checks one against this vault before any coin moves
audit record written to desk/retire-record.json
```

`--successor DIR` is the sealed folder of a vault made by a new ceremony, with new keys
throughout. A successor that passes replaces the `no successor given` line with
`successor <wallet id>: timelock <N> is not shorter, 3-of-5 is not smaller, and none of its 15 keys appears in this vault, nor does a key of its Hot and escape wallets`.
It is refused when the folder does not verify as a whole, its recovery timelock is shorter, its federation smaller, any
of its keys is one that this vault uses for anything, the address keys of the Hot and escape wallets included, or it is on
another network. Only the same Hot wallet or the same escape wallet may come back in its own place, and the line then
names it. `--record` writes the plan
as JSON once: an existing record is never replaced, and a second run with the same file is
refused. Keep it with the vault's papers.

The coins themselves move by one of the routes: to a Hot destination the successor's owner
controls, to the escape wallet, or by Recovery to the successor's address.

A vault with an empty Hot allowlist has the last route alone: a sweep is the Escape of a Hot spend.

### Rotate

`rotate` has three steps, and each adds a line to one audit record, `--record`. The trigger gives the order:

| `--trigger` | Order |
| --- | --- |
| `duress`, `compromise` | The sweep first, and the next vault afterwards. A lost key that somebody else may have is a compromise, and so is a guardian release that is known to be compromised |
| `patch`, `dead-node`, `key-change`, `forgotten-pin`, `lost-recovery-key`, `full-history` | The next vault first. `--successor` names its sealed folder, and without it no plan is made |

1. Plan. It lists the coins, says what each route can move, and with `--sweep` writes a pair of transactions for the sweep
   into a new folder. The payment of the pair is a small one to one of the Hot wallets, and goes out only under the first PIN.

   ```sh
   btc-policy-operator rotate plan --sealed desk/vault/sealed --trigger duress --record desk/rotation.jsonl \
       --core 127.0.0.1:8332 --core-auth desk/core.auth --sweep desk/sweep
   ```

   `NO SWEEP CAN BE COMPOSED NOW` comes with the reason. The plan is recorded all the same, unless you asked for `--sweep`.
   The record is written before the folder. If the command then says that the
   folder could not be written, use nothing that is in it, and run the command again with a new folder.

2. Sign both files as for [a Hot spend](#a-hot-spend), and send them. **This ends the old vault.** Type `SPEND`, and then the **second** PIN.

   ```sh
   btc-policy-operator rotate sweep --sealed desk/vault/sealed --record desk/rotation.jsonl \
       --key desk/coordinator.key --hot desk/sweep/hot.psbt --escape desk/sweep/escape.psbt --core 127.0.0.1:8332 \
       --core-auth desk/core.auth --journal desk/journal --valid-secs 540 --watch-grace-secs 300
   ```

   Before it asks, it names the coins that the sweep leaves behind, such as a deposit that arrived after the plan. Only
   Recovery moves those. Exit 0 means that your own Bitcoin Core showed the Escape. An Escape that the escape wallet has to
   pay for can end with `inconclusive`: look at `status` and at the escape wallet, and go on with the last step.

3. Once the sweep has confirmed, stop every `watch` of the old vault, and end the rotation.

   ```sh
   btc-policy-operator rotate complete --sealed desk/vault/sealed --record desk/rotation.jsonl \
       --core 127.0.0.1:8332 --core-auth desk/core.auth --journal desk/journal
   ```

   It looks at the confirmed chain and believes no guardian. After `duress` or `compromise`, and once every coin of the sweep
   is spent there, it deletes what the watch kept of the old guardians: `<journal>.<first 16 characters of the manifest
   hash>.watch`. It cannot find a watch on another machine, one with another `--journal`, a timer that starts one, or a
   `--log` file. End and delete those yourself, and keep the journal. After any other trigger nothing is deleted, and the
   watch goes on for as long as the vault can still get coins.

   Without `--successor` it says `THE ROTATION IS NOT COMPLETE before the next vault exists`. Make that vault with new keys
   and new PINs, and run the step again with `--successor DIR`.

   It exits 0 once the end is in the record, also without `--successor`. When the coins are gone and neither the
   chain nor an earlier run shows the Escape, the end is inconclusive: the deletion and the record stand, the whole report
   goes to standard error, and the exit status is 1. A refusal exits 1 too, and says what was deleted, if anything was.

What `rotate complete` can answer besides:

| Answer | What to do |
| --- | --- |
| `… coin(s) of the last sweep are not spent on the confirmed chain` | Keep the watch running and run it again later |
| `the chain has the payment of the pair, so nothing was swept. THE VAULT CAN STILL BE OPEN` | The PIN was the first one, or a freeze came after guardians had released that payment. Begin again with `rotate plan`, and type the second PIN. If the vault is locked down, only Recovery moves what is left |
| `… were never seen on the confirmed chain` | A coin of the sweep was itself unconfirmed. Only the Escape in a block ends the rotation. If the transaction that makes the coin can no longer confirm, begin again with `rotate plan` |
| `THE CHAIN DOES NOT SHOW THE ESCAPE`, exit 1 | Another transaction took the coins. Look in the escape wallet, and ask each guardian for its Lockdown with `status` |
| `WHETHER THE CHAIN HAS THE ESCAPE … IS UNKNOWN`, exit 1 | This Bitcoin Core has deleted a block that is needed. Run it again with one that has the blocks since the sweep |
| `An earlier run saw its Escape … confirmed` | This Bitcoin Core did not give a block that is needed, so this run did not see it. No block that it gave has the payment of a pair with the same coins. The rotation is ended |
| `NO FILE OF A WATCH WAS BESIDE --journal` | An earlier run of this step deleted it, or you moved it away, or the watch used another `--journal` or none, or never ran. Run it again with the `--journal` that the watch was given, by the same name |
| `the record has no sweep of this vault` | If `freeze` or `spend submit` sent the sweep, name it with `--request` and the commitment id that the command printed |
| `another watch holds …` | End that watch |

The audit record names your coins. It is one JSON object per line, readable by you alone. Its last line lists every key of
the old vault: none may be used again.

### Close the old address

Retire the address, so that nobody is given it again:

```sh
btc-policy-operator receive --sealed desk/vault/sealed --retire
```

It writes `desk/vault/sealed.<first 16 characters of the wallet id>.retired` beside the sealed folder, and `receive`
on that folder then refuses. The mark does not travel with the folder when you copy, move or rename it, and it cannot stop a payment: tell
everyone who has the address. Keep the sealed folder and the cold keys, and run `balance` from time to time: a late
deposit raises no alert, and Recovery moves it once its lock has matured.

**If you were coerced**, follow this order. First cut the power of the coordinator. Do nothing while you may still be
captive. Once you are safe, verify Lockdown with `/healthz` of every guardian and with nothing else. Do not send anything
through a relay that may be hostile. The help of `freeze`, `rotate`, `retire`, `escape-wallet` and `recover` ends with this order.

## 11. Mainnet

The evidence in this repository is from regtest. The programs refuse `network = "bitcoin"`
unless told otherwise, and one of them always does.

| Command | Answer |
| --- | --- |
| Guardian receives a configuration for `bitcoin` without `--pilot-mainnet` | Setup refuses with `network` |
| The same with `--pilot-mainnet` | Proceeds. The flag is the operator's statement that this is an approved pilot |
| `btc-policy-operator test-sign` on a `bitcoin` vault | `refused: the built-in test signer never signs for network bitcoin: use an external signer`. No flag changes this |

The other operator commands take no such flag: they hold no vault key. A `bitcoin` vault
moves only through guardians started with `--pilot-mainnet` and a user signer of its own.

**Real devices before real money.** A simulator shows what the firmware does, and not what a person with a screen and
buttons does. Before the first deposit to a `bitcoin` vault made for hardware signers, you and at least two recovery key holders do
this on `signet`, with the models and firmware versions you will use, on a vault with the same threshold and number of guardians:

1. [Register the vault on each device](#register-the-vault-on-each-device), with the address comparison.
2. Sign a Spend, reading both reviews. Every guardian accepts it, and it confirms.
3. Sign a Refresh. It confirms.
4. Sign a Recovery that `recover finalize` accepts, or a challenge that `backup verify --cold-proof` accepts.
5. With as many escape keys as it takes to spend, sign a challenge that `backup verify --escape-proof` accepts.

Write down each model with its firmware version. After a firmware change, do it again.

## 12. The drill

`tests/regtest/drill.sh` runs sections 2 to 11 with the installed programs alone, on one
machine: five guardians, each in its own network and mount namespace with its own Bitcoin
Core, a coordinator, an escape wallet over TLS and the cold key holders. It needs
unprivileged user namespaces and takes several minutes.

```sh
tests/regtest/drill.sh
```

```text
setup: six vaults: the coordinator saw every guardian serving under its setup attempt, and btc-policy-verify and the independent encoder accepted their sealed sets
isolation: each guardian keeps only its host values and key in its process
…
guide-rehearsal: section 13 ran through setup and a Hot spend, then lost its quorum; Recovery was refused twice, later confirmed, and the backup was verified
drill: PASS, 33 steps recorded in .lake/drill-record.json
```

The record lists every step with its outcome. Set `DRILL_RECORD` to write it elsewhere. The
steps include setup, the isolation check, the mainnet refusals, startup, a Hot spend, a
Refresh, failover past a dead guardian, status after one, two and three losses, the refused
replacement, Recovery refused with one key, refused before the
lock and confirmed after it with no guardian alive, a spend entered through another journal that
`watch` raises as `UNREQUESTED_PENDING_COMMITMENT` inside its Hold, the four ends of a submission (observed, no
delivery, inconclusive, and stopped during its watch), the second-PIN freeze, the Escape
package through the escape wallet, the Duress freeze, the standalone Escape, a rotation with one guardian dead (the
sweep, the end refused while its Escape waits, and the end after the escape wallet spent it on), the backup check
and its refusals, the retirement plan and its refusals, the rehearsal of section 13 pasted as
this guide prints it, and the scan of everything the
coordinator holds for every secret of the run.

## 13. Rehearsal on one machine

This runs the main path of sections 2 to 10 on regtest with every role on one machine, which
a real vault never does. It needs Linux, `bash`, the three programs, Bitcoin Core 31
(`bitcoin-cli --version`), `jq` and the usual `awk`, `sed` and `grep`.
The development shell of this repository has Bitcoin Core. Start there, and use that one
shell for every step:

```sh
nix develop --no-update-lock-file
export PATH="$HOME/.local/bin:$PATH"
```

The rehearsal leaves out the Refresh (the example policy makes a coin wait 30 days), the
freeze, the escape wallet and the encrypted restore of section 9. The drill of section 12
runs the first three, over TLS between separate hosts.

1. Make a new folder on tmpfs. If the folder exists, an earlier attempt left it: stop here
   and see "Starting over" at the end.

   ```sh
   mkdir -m 700 /dev/shm/vault-rehearsal && cd /dev/shm/vault-rehearsal
   ```

2. Bitcoin Core, three wallets and a hundred and one blocks. `RPC` is Bitcoin Core's port
   and the guardians take the five ports from `BASE` up. If `ss -ltn` shows one of them
   taken, choose others.

   ```sh
   mkdir -m 700 core desk keys
   RPC=18443; BASE=18500
   bitcoind -regtest -datadir="$PWD/core" -daemon -txindex=1 -listen=0 -rpcport=$RPC \
       -fallbackfee=0.0002
   cli() { bitcoin-cli -regtest -datadir="$PWD/core" -rpcport=$RPC "$@"; }
   cli -rpcwait getblockcount
   for w in miner hot escape-0 escape-1 escape-2; do cli createwallet $w > /dev/null; done
   MINER=$(cli -rpcwallet=miner getnewaddress)
   cli generatetoaddress 101 "$MINER" > /dev/null
   CORE="--core 127.0.0.1:$RPC --core-auth core/regtest/.cookie"
   S=desk/vault/sealed
   ```

   It prints `Bitcoin Core starting` and then `0`.

3. Keys. On regtest the user key and the cold keys are throwaway files for the test signer.
   A real user or recovery key is never made this way: it comes from the signer that holds
   it. The escape wallet is any two of three keys, each in a Bitcoin Core wallet of its own, and its coins wait
   `older(2016)`, which is fourteen days of blocks.

   ```sh
   pub() { awk '/^pubkey/ {print $2}' "$1"; }
   btc-policy-operator key new --out desk/coordinator.key > desk/coordinator.pub
   for k in user cold-0 cold-1 cold-2; do btc-policy-operator key new --out keys/$k.key > keys/$k.pub; done
   desc() { cli -rpcwallet=$1 listdescriptors | jq -r '.descriptors[] | select(.internal == false) | select(.desc | startswith("wpkh(")) | .desc'; }
   HOT=$(desc hot)
   key() { desc $1 | sed 's/^wpkh(//; s/)#.*$//'; }
   ESCAPE="wsh(and_v(v:multi(2,$(key escape-0),$(key escape-1),$(key escape-2)),older(2016)))"
   ESCAPE="$ESCAPE#$(cli getdescriptorinfo "$ESCAPE" | jq -r .checksum)"
   echo "$ESCAPE"; echo "$HOT"
   ```

   It prints one `wsh(and_v(v:multi(2,[…]tpub…/0/*,…),older(2016)))#…` descriptor and one `wpkh([…]tpub…/0/*)#…`.

4. Start a guardian in each of five terminals. Use ports 18500 through 18504 with the
   Bitcoin Core instance you started. Supply its test cookie to each guardian on standard input.

   ```sh
   btc-policy-node --endpoint 127.0.0.1:18500 --backend 127.0.0.1:18443 --allow-weak-kdf \
       < <(awk '{print}' /dev/shm/vault-rehearsal/core/regtest/.cookie)
   ```

5. At the desk run setup.

   ```sh
   btc-policy-operator setup --key desk/coordinator.key --out desk/vault
   ```

   Choose regtest, `false` for the wallet policy, the user public key, the three cold public
   keys as a JSON array and a raw recovery timelock
   of 4194305 for a 512-second rehearsal. Give it `ESCAPE`, `HOT` and the five pairing codes.
   In the policy use a Hold of 15 seconds, a duress delay of 5 seconds and a commitment age of
   600 seconds. Use 50 million satoshis per transaction and 100 million per window. Choose
   172800 seconds for the Hot window, 8 for the last derivation index, 1 for the policy version,
   and 30 seconds for combine slack. Accept the other defaults and enter `5` for the guardian count.

6. Confirm the timelock and compare the configuration check code on all five screens before
   typing two distinct test PINs twice. Use `correct horse` for the Normal PIN in step 8.
   Wait for `Vault ready` and run the verifier.

   ```sh
   S=desk/vault/sealed
   btc-policy-verify verify "$S"
   ```

7. Each guardian displays `serving point reached`. Wait for each to build its descriptor
   wallet and for the status report to end in `status: ok`.

   ```sh
   (umask 077; : >> desk/journal)
   btc-policy-operator status --sealed "$S" --journal desk/journal
   ```

8. Fund the vault with one bitcoin and spend 0.3 of it (section 5). The hold is 15 seconds.

   ```sh
   cli -rpcwallet=miner sendtoaddress "$(btc-policy-operator receive --sealed $S)" 1
   cli generatetoaddress 1 "$MINER" > /dev/null
   PAYEE=$(cli -rpcwallet=hot getnewaddress)
   SPEND_PLAN=$(btc-policy-operator spend plan --sealed $S $CORE --destination "$PAYEE" --amount 30000000 --out desk/spend-1) || exit 1
   printf '%s\n' "$SPEND_PLAN"
   HOT_TXID=$(printf '%s\n' "$SPEND_PLAN" | awk '$1 == "hot.psbt" {print $2}')
   btc-policy-verify validate $S desk/spend-1/request.json
   btc-policy-operator test-sign --sealed $S --key keys/user.key --psbt desk/spend-1/hot.psbt --psbt desk/spend-1/escape.psbt
   printf 'SPEND\ncorrect horse\n' | btc-policy-operator spend submit --sealed $S --key desk/coordinator.key \
       --hot desk/spend-1/hot.psbt --escape desk/spend-1/escape.psbt $CORE --journal desk/journal \
       --valid-secs 540 --watch-grace-secs 240 --save desk/spend-1/signed.json > desk/spend-1/submit.txt 2>&1 &
   SUBMIT=$!
   for _ in $(seq 1 60); do grep -q "^watching" desk/spend-1/submit.txt && break; sleep 1; done
   cat desk/spend-1/submit.txt
   btc-policy-operator status --sealed $S --journal desk/journal
   for _ in $(seq 1 90); do
       cli getrawmempool | jq -e --arg tx "$HOT_TXID" 'index($tx) != null' >/dev/null && break
       sleep 1
   done
   cli getrawmempool | jq -e --arg tx "$HOT_TXID" 'select(index($tx) != null)' || exit 1
   cli generatetoaddress 1 "$MINER" > /dev/null
   wait $SUBMIT; echo "exit $?"
   tail -n 1 desk/spend-1/submit.txt
   cli -rpcwallet=hot getbalance
   ```

   In order: the deposit's transaction id; the plan; the display of both transactions, from the
   verifier, from the test signer before it reads the key and from the submission, which runs in the
   background here; two `signed` lines; `node 0 accepted` with its commitment and the warning; a status with
   `pending 1` on guardian 0 and `status: ok`; the `hot.psbt` transaction id from the plan, in the mempool;
   after up to a minute `exit 0` and the `observed` line, when the submission's next look at Bitcoin Core
   finds the transaction; and the Hot wallet's balance, `0.30000000`.

9. Stop the five guardian processes from their terminals. Verify that the threshold is lost,
   then attempt Recovery before the timelock matures. Status gives `QUORUM LOST` and exit 3.
   Recovery reports the coin and refuses to spend it at this height.

   ```sh
   btc-policy-operator status --sealed "$S" --journal desk/journal
   TO=$(cli -rpcwallet=miner getnewaddress)
   btc-policy-operator recover plan --sealed "$S" $CORE --to "$TO" --fee 10000 --out desk/recovery.psbt
   ```

10. Let the lock mature. On regtest, move the chain's clock 700 seconds ahead and mine eleven
    blocks. Then plan and sign the Recovery, from the descriptor backup alone, and send it.

    ```sh
    cli setmocktime $(( $(date +%s) + 700 ))
    cli generatetoaddress 11 "$MINER" > /dev/null
    cli setmocktime 0
    B=$S/descriptor-backup.json
    btc-policy-operator recover plan --backup $B $CORE --to "$TO" --fee 10000 --out desk/recovery.psbt
    btc-policy-operator test-sign --sealed $S --key keys/cold-0.key --psbt desk/recovery.psbt
    btc-policy-operator recover finalize --backup $B $CORE --psbt desk/recovery.psbt --out desk/recovery.hex; echo "exit $?"
    btc-policy-operator test-sign --sealed $S --key keys/cold-2.key --psbt desk/recovery.psbt
    btc-policy-operator recover finalize --backup $B $CORE --psbt desk/recovery.psbt --out desk/recovery.hex --broadcast yes
    cli generatetoaddress 1 "$MINER" > /dev/null
    cli -rpcwallet=miner getreceivedbyaddress "$TO"
    ```

    The one-key refusal has `exit 1`. The last lines are `broadcast <txid>` and `0.69989719`.

11. Check the backup and print the retirement plan (sections 9 and 10).

    ```sh
    btc-policy-operator backup challenge --sealed $S --out desk/challenge.psbt --escape-out desk/escape.psbt
    btc-policy-operator test-sign --sealed $S --key keys/cold-0.key --psbt desk/challenge.psbt
    btc-policy-operator test-sign --sealed $S --key keys/cold-1.key --psbt desk/challenge.psbt
    for w in escape-0 escape-2; do
        SIGNED=$(cli -rpcwallet=$w walletprocesspsbt "$(cat desk/escape.psbt)" true ALL true false | jq -r .psbt)
        echo "$SIGNED" > desk/escape.psbt
    done
    btc-policy-operator backup verify $S --expect-generation "$(cat $S/manifest-hash.txt)" \
        --cold-proof desk/challenge.psbt --escape-proof desk/escape.psbt
    btc-policy-operator retire plan --sealed $S --balance 69989719 --record desk/retire-record.json
    ```

    The check ends with `backup: verified`. The plan lists the three routes for this vault
    and ends with `audit record written to desk/retire-record.json`. It reads the sealed set
    alone, so it lists routes 1 and 2 even though no guardian of this vault is left.

12. Stop Bitcoin Core. It prints `Bitcoin Core stopping`.

    ```sh
    cli stop
    ```

    Then leave the folder and remove it: `cd /dev/shm && rm -r /dev/shm/vault-rehearsal`.

**Starting over.** Stop the five guardian processes and run `cli stop`. Remove the rehearsal
folder as in step 12 or use another folder name for a fresh run.
