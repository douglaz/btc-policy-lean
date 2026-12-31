"""Revision-5 3-of-5 federation on five network-separated hosts, over TLS 1.3.

Runs as PID 1 of the private PID, mount and network namespaces that
tests/regtest/multihost.sh creates, over the installed node and verifier only. hosts.py gives
every signer and its own bitcoind one network namespace with one routable address, so each
signer-to-signer byte, each coordinator request and each export crosses a link the harness
captures. Six fresh vaults:

  A  the routable listener's access rules, Hot spend, Refresh, the silent Duress prefix,
     Lockdown and a standalone Escape
  B  the default export window: a below-floor Escape exported to a remote escape wallet in
     (T + 60, T + 180], then a 1p1c package
  R  cold 2-of-3 Recovery refused before its CSV lock and mined after it
  D  a signer unplugged across a Normal Hot: its peers' delivery reports rise once a delivery
     to it runs out of retries, and clear when it is plugged in again
  E  the same outage on the same schedule under the Duress PIN: the same reads before T
  M  every routable endpoint form at once: signers pinned by an IPv6 literal, by a host name
     and by an IPv4 literal behind the IPv6 wildcard address, across a Normal Hot

The capture then shows that every IPv4 connection to a signer or to the escape wallet was
TLS 1.3, and that nothing the harness sent or holds crossed such a link in the clear. It reads
no IPv6 frame.
"""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import time

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1]),
                str(Path(__file__).resolve().parents[1] / "node")]
import ceremony as c
import f22_audit as audit
import federation as f
import hosts as h
import journey as j
import lifecycle as l
import tls as t
import tls_checks as checks
from ceremony import insist
from journey import COIN, log, until
from s25_ingress import envelope

READS = t.READS
# Each signer port's vault and node, for the coordinator's connections.
DIAL = {}


class Daemon(j.Core):
    """bitcoind i on host i: RPC on the host's loopback, P2P on its routable address."""

    def __init__(self, root, inventory, host):
        super().__init__(root, inventory, f"core-{host.index}")
        self.host, self.p2p = host, l.port()

    def __call__(self, method, *params, wallet=""):
        return self.host.call(super().__call__, method, *params, wallet=wallet)

    def mesh(self, lower):
        self.network = (f"listen=1\ndiscover=0\nbind={self.host.address}:{self.p2p}\n" +
                        "".join(f"addnode={peer.host.address}:{peer.p2p}\n" for peer in lower))

    def command(self):
        return self.host.wrap(super().command())


class Vault(j.Vault):
    """The guardian spawned on host k runs beside backend k; each signer has its own read
    credential. The signer on host 4 binds the wildcard address through `listen_addr`; the others
    bind their sealed endpoint. The test holds the keys of the guardians on hosts 1 and 2, whose
    channel certificates and envelopes it makes."""

    wildcard = "0.0.0.0"
    held = (1, 2)

    def __init__(self, name, root, chain, inventory, net, operator=None, *, binary):
        self.bearer = [c.secret(inventory, 32).hex() for _ in net.hosts]
        self.net = net
        super().__init__(name, root, [daemon.backend for daemon in chain.daemons], inventory, operator,
                         binary=binary, recovery_lock=f.LOCK, hosts=[self.pinned(host)[0] for host in net.hosts])
        nodes = self.v.manifest["nodes"]
        insist([node["transport_endpoints"] for node in nodes] ==
               [[f"{self.pinned(host)[0]}:{port}"] for host, port in zip(self.hosts, self.ports)],
               "the sealed endpoints are not one routable address per host")
        self.keys = [bytes.fromhex(node["channel_pubkey"]) for node in nodes]
        # The member whose certificate the harness presents, and the other member it holds.
        self.member, self.other = self.held_nodes
        self.contexts = t.callers(self.folder, self.v.manifest["manifest_hash"], self.v.coordinator,
                                  c.channel_scalar(self.v.signing_scalars[self.member]))
        DIAL.update({port: (self, index) for index, port in enumerate(self.ports)})

    @property
    def hosts(self):
        """The host of each node, in node order."""
        return [self.net.hosts[spawned] for spawned in self.spawned]

    @property
    def wild(self):
        """The node that listens on the wildcard address: the one on host 4."""
        return self.node(4)

    def wrap(self, spawned):
        return self.net.hosts[spawned].wrap

    def pinned(self, host):
        """The host the manifest pins for the signer on `host`, and the address that reaches it."""
        return host.address, host.address

    def local(self, index, top):
        keys = {"listen_addr": f"{self.wildcard}:{top['listen_port']}"} if index == self.wild else {}
        return keys, f'\n[read_auth]\nbearer_hex = "{self.bearer[index]}"\n'

    def address(self, index):
        return self.pinned(self.hosts[index])[1], self.ports[index]

    def connection(self, index, made=None):
        """A connection to signer `index` that proves the signer's certificate first. `made` is a
        TLS context, or the name of one this vault keeps."""
        made = made if not isinstance(made, (str, type(None))) else self.contexts[made]
        return t.Pinned(*self.address(index), made, lambda der: t.bound(
            der, self.v.manifest["manifest_hash"], t.CHANNEL, self.keys[index]))


class DefaultWindow(Vault):
    """Leaves the export window to the node's defaults: (T + 60, T + 180]."""

    timing = j.TIMING | {"combine_slack_secs": 180, "delivery_horizon_secs": 60}
    unset = ("combine_slack_secs", "delivery_horizon_secs")


def connect(port):
    vault, index = DIAL[port]
    return vault.connection(index, "coordinator")


def unauthenticated(vault, indexes=range(5)):
    """The one answer every signer gives every caller that may not read: 401 and no body."""
    answers = set()
    for index in indexes:
        others = [f"Authorization: Bearer {vault.bearer[(index + 1) % 5]}\r\n",
                  f"Authorization: Basic {vault.bearer[index]}\r\n"]
        answers.add(t.unauthenticated(lambda who: vault.connection(index, who), others))
    insist(len(answers) == 1, "unauthenticated reads differ between signers")
    return answers.pop()


def bearer_reads(vault, locked):
    """The node-local read credential reads all three routes, as the coordinator's certificate does."""
    for index, port in enumerate(vault.ports):
        header = {"Authorization": f"Bearer {vault.bearer[index]}"}
        for path in READS:
            status, body = t.exchange(vault.connection(index), "GET", path, headers=header)
            insist(status == 200, f"read credential refused on {path}: HTTP {status}")
            mine, theirs = json.loads(body), l.read_surface(port, path)
            if path == "/healthz":
                l.check_health(mine, locked)
                mine, theirs = (dict(row, last_deadline_tick=0) for row in (mine, theirs))
            insist(mine == theirs, f"{path} differs between the read credential and the coordinator")


def kit_reads(vault, operator, cwd):
    """`status --bearers`: with each signer's own credential every read is answered, and with another's none is."""
    for shift, unread in ((0, 0), (1, 5)):
        path = vault.folder / f"bearers-{shift}"
        c.write_private(path, "".join(f"{index} {vault.bearer[(index + shift) % 5]}\n" for index in range(5)))
        run = subprocess.run([operator, "status", "--sealed", vault.v.sealed, "--bearers", path], env={}, cwd=cwd,
                             capture_output=True, text=True, timeout=120)
        insist(run.returncode in (0, 3) and run.stdout.count("UNREACHABLE (HTTP 401)") == unread and
               run.stdout.count("UNREAD (HTTP 401)") == 2 * unread, f"status with the credentials of --bearers: {run}")


def access(vault):
    """Who the routable listener serves, before any request reaches a handler."""
    idle = unauthenticated(vault)
    bearer_reads(vault, False)
    t.admission(vault.address(0), vault.contexts, vault.bearer[0])
    # The signer on host 4 listens on every address. Only its sealed endpoint is served.
    port = vault.ports[vault.wild]
    insist(vault.hosts[vault.wild].call(t.dropped, vault.contexts["coordinator"], ("127.0.0.1", port),
                               b"GET /healthz HTTP/1.1\r\n\r\n"),
           "a connection to an address the manifest does not pin was served")
    crowded(vault, vault.wild, range(4))
    log("access: /channel serves member certificates only and /sign the coordinator's only; every other "
        "caller, the read credential included, is dropped before its body")
    log("access: unauthenticated reads get one empty 401 on 5 signers; the read credential reads all three routes")
    return idle


def crowded(vault, target, spawned):
    """API-26 on installed guardians: beside a stranger that takes every place it can, signer `target`
    still answers a member from the addresses pinned for the signers on the hosts `spawned`."""
    address = vault.address(target)
    with checks.Crowd(address, h.HARNESS, 128) as crowd:
        until(lambda: crowd.turn() or crowd.peak == 96, 30, "a crowd in the common places")
        for index in spawned:
            host = vault.net.hosts[index]
            insist(host.call(checks.relayed, vault.contexts["member"], address, host.address),
                   "a relay from another signer's host was not served beside a crowd")
        crowd.turn()
    insist(crowd.peak == 96, f"{crowd.peak} connections from the harness kept a place, not 96")
    log(f"share: beside 96 silent connections from one address, signer {target} answered a member from "
        f"{len(spawned)} other signers' addresses")


def wrong_sender(vault):
    """A member's certificate carries that member's envelopes only (NCH-44)."""
    v = vault.v

    member, other = vault.member, vault.other
    recipient = min(set(range(5)) - {member, other})

    def post(sender, stamp):
        key = int.from_bytes(c.channel_scalar(v.signing_scalars[sender]), "big")
        body = envelope(b"{}", os.urandom(16), stamp, wallet=bytes.fromhex(v.manifest["wallet_id"]),
                        manifest=bytes.fromhex(v.manifest["manifest_hash"]), key=key, sender=sender,
                        recipient=recipient)
        status, answer = t.exchange(vault.connection(recipient, "member"), "POST", "/channel", body)
        return status, json.loads(answer)

    now = int(time.time())
    insist(post(other, now) == (400, {"status": "REJECTED", "reason": "UNKNOWN_SENDER"}),
           "another member's signed envelope was taken on a member's certificate")
    insist(post(member, now - 400) == (400, {"status": "REJECTED", "reason": "STALE_TIMESTAMP"}),
           "a member's own envelope did not pass the sender check")
    log(f"access: member {member}'s certificate carrying member {other}'s signed envelope got UNKNOWN_SENDER; "
        "its own stale envelope passed the sender check and got STALE_TIMESTAMP")


def plaintext_probe(vault):
    """One request in the clear to a TLS listener. It gets no HTTP answer, and the capture must find it."""
    probe = b"GET /healthz HTTP/1.1\r\nX-Probe: " + os.urandom(16).hex().encode() + b"\r\n\r\n"
    with socket.create_connection(vault.address(0), timeout=5) as client:
        client.sendall(probe)
        try:
            answer = client.recv(4096)
        except OSError:
            answer = b""
    insist(not answer.startswith(b"HTTP/"), "a routable listener answered a plaintext request")
    return probe


def scenario_a(a, chain, binary, cwd, deposit, spare):
    with a.nodes(binary, cwd):
        j.health(a.ports, False)
        # WTC-6: each signer's vault cache is served by a descriptor wallet on its own bitcoind.
        j.wallet_serving(a.ports, [True] * 5)
        probe = plaintext_probe(a)
        idle = access(a)
        kit_reads(a, binary.with_name("btc-policy-operator"), cwd)
        wrong_sender(a)
        change, latest_fire, normal = j.hot_spend(a, chain, deposit, spare)
        coin = j.refresh(a, chain, [change, spare])
        j.lockdown_escape(a, chain, coin, *j.duress_escape(a, chain, coin, latest_fire, normal))
        insist(unauthenticated(a) == idle, "unauthenticated reads changed under Lockdown")
        bearer_reads(a, True)
        log("access: the same empty 401 and the same credentialed reads under Lockdown")
    return probe, idle


def observed(vault, indexes):
    """What a reader learns from each connected signer, without the heartbeat, the commitment id
    and the second a report was raised."""
    rows = []
    for index in indexes:
        port = vault.ports[index]
        health = l.read_surface(port, "/healthz")
        l.check_health(health, False)
        peers = [dict(peer, failing_since=peer["failing_since"] is not None) for peer in health["peers"]]
        rows.append((dict(health, last_deadline_tick=0, peers=peers),
                     len(l.read_surface(port, "/pending")["pending"]), l.read_surface(port, "/events?since=0")))
    return rows


def reports(vault, indexes):
    return [l.read_surface(vault.ports[index], "/healthz")["peers"] for index in indexes]


def clear(index):
    return [{"member": member, "ok": True, "failing_since": None} for member in range(5) if member != index]


def rejoin(chain, host):
    """The backend on `host` dials again any backend peer it lost while unplugged."""
    lone, = (daemon for daemon in chain.daemons if daemon.host is host)

    def meshed():
        if len(lone("getpeerinfo")) >= 4:
            return True
        for peer in chain.daemons:
            if peer is not lone:
                lone("addnode", f"{peer.host.address}:{peer.p2p}", "onetry")

    until(meshed, 30, "the unplugged backend back in the peer mesh")


class Outage(Vault):
    """Room before T for a delivery to signer 4 to run out of retries."""

    timing = j.TIMING | {"hold_secs": 50, "duress_delay_secs": 45}


def outage(vault, coin, pin, idle):
    """Unplug signer 4, have a Spend accepted, and let one short-lived request expire undelivered.
    Returns the accepted row, the Hot's txid and what the connected signers then show a reader."""
    insist(reports(vault, range(5)) == [clear(index) for index in range(5)], "a fresh signer reports a failing peer")
    # The reads of two fresh vaults are compared, so both vaults have ended their start.
    until(lambda: all(j.settled(l.read_surface(port, "/healthz")) for port in vault.ports), 60,
          "every fresh signer's wallet and cache")
    vault.hosts[4].cable(False)
    spend, hot_txid, _ = j.pair(vault.v, coin, 10_000_000, 4000)
    row = j.accepted(vault.ports[0], vault.request("spend", pin, **spend), vault.timing["hold_secs"])
    until(lambda: f.pending(vault.ports[:4], [row["commitment_id"]]), 10, "the Spend on the connected signers")
    # A refused request is relayed like any other, and its Carrier is given up at its expiry. No
    # answer waits on the unplugged signer, so a short expiry is enough for the connected ones:
    # only the deliveries to the unplugged signer run out, which the reports below require.
    probe, _ = j.psbt(vault.v, [coin], [l.txout(coin[2] - 5000, j.vault_script(vault.v))])
    sent = int(time.time())
    j.refused(vault.ports[0], vault.request("refresh", primary=probe, expiry=sent + 5), "REFRESH_SUBORDINATED",
              "refresh_subordination")

    seen = []

    def raised():
        seen[:] = reports(vault, range(4))
        return all(report[:-1] == clear(index)[:-1] and report[-1]["member"] == 4 and report[-1]["ok"] is False
                   and sent <= report[-1]["failing_since"] <= time.time() for index, report in enumerate(seen))

    try:
        until(raised, 30, "a failing report for the unplugged signer on its four peers")
    except ValueError as error:
        raise ValueError(f"{error}: {seen} after a request sent at {sent}") from None
    insist(unauthenticated(vault, range(4)) == idle, f"unauthenticated reads changed under the {pin or 'normal'} PIN")
    return row, hot_txid, observed(vault, range(4))


class Forms(Vault):
    """Every routable endpoint form of MAN-4 in one vault. Signers 0 and 1 are pinned by an
    IPv6 literal, signers 2 and 3 by a host name that the run's hosts file gives an IPv4 and
    an IPv6 address, and signer 4 by an IPv4 literal while it listens on the IPv6 wildcard."""

    timing = j.TIMING | {"hold_secs": 35, "duress_delay_secs": 30}
    wildcard = "[::]"

    def pinned(self, host):
        literal = (f"[{host.address6}]", host.address6)
        return (literal, literal, (host.name, host.address), (host.name, host.address6),
                (host.address, host.address))[host.index]


def scenario_m(m, chain, binary, cwd, coin, idle):
    """One Normal Hot through signers reached by every endpoint form. Each signer relays a short
    request to its four peers, and none gives a delivery up: scenario D shows the report a link
    that cannot be dialed leaves by then."""
    with m.nodes(binary, cwd):
        j.health(m.ports, False)
        insist(unauthenticated(m) == idle, "unauthenticated reads differ between the endpoint forms")
        bearer_reads(m, False)
        for index in (0, 3):
            t.admission(m.address(index), m.contexts, m.bearer[index])
        # The signer on host 4 listens on every address of both families. Only its sealed IPv4
        # endpoint is served.
        wild = m.wild
        for address in (m.hosts[wild].address6, "::1", "127.0.0.1"):
            insist(m.hosts[wild].call(t.dropped, m.contexts["coordinator"], (address, m.ports[wild]),
                                   b"GET /healthz HTTP/1.1\r\n\r\n"),
                   f"served at an address no endpoint form pins: {address}")
        crowded(m, wild, (2,))
        row, hot_txid, _ = f.accept_hot(m, coin)
        until(lambda: f.pending(m.ports, [row["commitment_id"]]), 10, "the Spend on the signers of every endpoint form")
        probe, _ = j.psbt(m.v, [coin], [l.txout(coin[2] - 5000, j.vault_script(m.v))])
        sent = int(time.time())
        for port in m.ports:
            j.refused(port, m.request("refresh", primary=probe, expiry=sent + 12), "REFRESH_SUBORDINATED",
                      "refresh_subordination")
        time.sleep(max(0, sent + 18 - time.time()))
        insist(reports(m, range(5)) == [clear(index) for index in range(5)],
               "a signer gave up a delivery to a peer pinned by another endpoint form")
        j.hot_release(m, chain, row, hot_txid, m.ports)
    log("forms: signers pinned by an IPv6 literal, by a host name with an IPv4 or an IPv6 address and by an "
        "IPv4 literal behind [::] held and released one Hot; every signer delivered to its four peers; an "
        "arrival at an unpinned address of either family was dropped")


def scenario_d(d, chain, binary, cwd, coin, idle):
    """Signer 4 is unplugged across a Normal Hot. Each peer that gave up a delivery to it reports
    it failing from then on, and well again after the next answered delivery."""
    with d.nodes(binary, cwd):
        j.health(d.ports, False)
        row, hot_txid, normal = outage(d, coin, None, idle)
        insist(time.time() < row["first_seen"] + row["remaining_secs"] - 5, "the outage outlasted the Hold")
        log("health: signer 4 unplugged; signers 0-3 report it failing since a delivery to it ran out of "
            "retries, and report each other well")
        d.hosts[4].cable(True)
        rejoin(chain, d.hosts[4])
        until(lambda: reports(d, range(5)) == [clear(index) for index in range(5)], 15,
              "a clear report once the signer is plugged in again")
        until(lambda: f.pending(d.ports, [row["commitment_id"]]), 10, "the Hot on the signer that was unplugged")
        log("health: plugged in again, the next answered delivery cleared the report on every signer")
        j.hot_release(d, chain, row, hot_txid, d.ports)
    return normal


def scenario_e(e, chain, binary, cwd, coin, idle, normal):
    """The same outage on the same schedule under the Duress PIN reads the same before T."""
    with e.nodes(binary, cwd):
        row, _, duress = outage(e, coin, "duress", idle)
        deadline = row["first_seen"] + e.timing["duress_delay_secs"]
        insist(time.time() < deadline - 1, "the outage sample crossed T")
        insist(duress == normal, f"reads under the Duress PIN differ from the Normal outage: {duress} {normal}")
        j.wait_lockdown(e.ports[:4], deadline)
        insist(unauthenticated(e, range(4)) == idle, "unauthenticated reads changed at Lockdown")
        e.hosts[4].cable(True)
        log("health: on the same schedule under the Duress PIN, /healthz with its raised peer report, "
            "/pending and /events read the same before T; the empty 401 never changed")
    # The guardians stopped at T, so the Escape may be in backend 0 alone. That one keeps it to itself:
    # Core times its announcements by the clock that the earlier scenarios moved ahead and back.
    for txid in chain.daemons[0].pool():
        chain.daemons[1]("sendrawtransaction", chain("getrawtransaction", txid))


def wire(sniffer, vaults, operator, probe):
    """Every captured connection to a signer or to the escape wallet is TLS 1.3, and nothing the
    harness sent or holds is readable in it. The plaintext probe is the one exception, which
    shows the capture reads these links."""
    needles = [b"HTTP/1.1", b"payload_b64", b"coord_sig", b"commitment_id", b"cHNidP8", b"Bearer ",
               operator.credential.hex().encode()]
    for vault in vaults:
        needles += [*vault.v.pins, *(bearer.encode() for bearer in vault.bearer),
                    vault.v.manifest["wallet_id"].encode(), vault.v.manifest["manifest_hash"].encode()]
    flows = list(sniffer.exchanges())
    plain = [request for *_, request, response in flows if not (t.sealed(request) and t.sealed(response))]
    readable = [request for *_, request, response in flows
                if any(needle in stream for stream in (request, response) for needle in needles)]
    insist(plain == [probe] and readable == [probe],
           f"plaintext on a captured link: {len(plain)} unsealed and {len(readable)} readable connections")
    # A ServerHello that selects TLS 1.3 carries supported_versions with 0x0304.
    insist(all(b"\x00\x2b\x00\x02\x03\x04" in response[:5 + int.from_bytes(response[3:5], "big")]
               for *_, request, response in flows if request != probe and response),
           "a captured connection did not select TLS 1.3")
    signers = {host.address for host in vaults[0].hosts}
    edges = {(client, server) for client, server, *_ in flows if client in signers and server in signers}
    exports = [flow for flow in flows if flow[2] == operator.server_port]
    insist(len(edges) == 20 and exports and all(client in signers for client, *_ in exports),
           "the capture misses a signer-to-signer link or the export link")
    size = sum(len(request) + len(response) for *_, request, response in flows)
    log(f"wire: {len(flows)} captured connections, {size} bytes, on all 20 signer-to-signer links, the "
        f"coordinator's links and the export link: all TLS 1.3, none readable; the plaintext probe was found")


def multihost(bindir):
    inventory = []
    binary, verifier = bindir / "btc-policy-node", bindir / "btc-policy-verify"
    l.connect, l.HEALTH = connect, l.HEALTH | {"peers"}
    with c.ram_folder("policy-multihost-") as root, l.stopping_guardians(), ExitStack() as stack:
        cwd = root / "cwd"
        cwd.mkdir()
        net = h.Net(ipv6=True)
        t.static_hosts(root, {net.hosts[2].name: net.hosts[2].address, net.hosts[3].name: net.hosts[3].address6})
        chain = f.Chain([Daemon(root, inventory, host) for host in net.hosts])
        operator = j.Operator(inventory, h.HARNESS, t.Identity(root, "operator"), l.port())
        kinds = {"a": Vault, "b": DefaultWindow, "r": Vault, "d": Outage, "e": Outage, "m": Forms}
        vaults = {name: kind(name, root, chain, inventory, net, operator if name == "b" else None, binary=binary)
                  for name, kind in kinds.items()}
        a, b, r, d, e, m = vaults.values()
        text = (b.v.sealed / "node-0.toml").read_text()
        insist(not any(key in text for key in b.unset) and "tls_pubkey_hex" in text,
               "vault B does not leave its export window to the defaults")
        sniffer = stack.enter_context(audit.Sniffer([*DIAL, operator.server_port], h.BRIDGE))
        stack.enter_context(f.serving(operator))
        stack.enter_context(chain.running())
        log("hosts: 5 network namespaces on one bridge, each with one signer address, its own loopback "
            "and its own bitcoind; the harness is the coordinator, the escape wallet and the capture point")
        j.ceremony_checks(a, binary, verifier, cwd)
        for vault in vaults.values():
            result = subprocess.run([verifier, "verify", vault.v.sealed], env={}, cwd=cwd, capture_output=True,
                                    timeout=60)
            insist(result.returncode == 0, "btc-policy-verify refused a routable sealed set")
        log(f"ceremony: btc-policy-verify accepted all {len(vaults)} routable sealed vaults")
        funds = {"a": [COIN, 50_000_000], "b": [COIN], "r": [COIN], "d": [COIN], "e": [COIN], "m": [COIN]}
        coins = {name: [chain.fund(vaults[name].v, amount) for amount in amounts] for name, amounts in funds.items()}
        chain.mine()
        probe, idle = scenario_a(a, chain, binary, cwd, *coins["a"])
        with b.nodes(binary, cwd):
            j.cpfp_export(b, chain, operator, *coins["b"])
        insist(not operator.errors and not operator.rejected, "the escape wallet reported a failed request")
        log("cpfp: exported over TLS 1.3 to the pinned escape wallet inside the default (T + 60, T + 180] window")
        with r.nodes(binary, cwd):
            f.cold_recovery(r, chain, *coins["r"])
        normal = scenario_d(d, chain, binary, cwd, *coins["d"], idle)
        scenario_e(e, chain, binary, cwd, *coins["e"], idle, normal)
        scenario_m(m, chain, binary, cwd, *coins["m"], idle)
        # No outside input poisons an installed node, so the poisoned signer is the test binary's
        # fault worker, on a routable address behind the same listener code. It reports no peers.
        host, l.HEALTH = net.hosts[0], l.HEALTH - {"peers"}
        checks.listener(root, json.loads(checks.VECTORS.read_text()), host.address, host.wrap)
        log("access: a signer that poisons itself on host 0 keeps the same empty 401, drops and credentialed reads")
    wire(sniffer, list(vaults.values()), operator, probe)
    log("multihost: PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bindir", type=Path, help="directory holding the built binaries")
    args = parser.parse_args()
    insist(os.getpid() == 1, "the multi-host federation requires its own PID namespace")
    try:
        multihost(j.install_binaries(args.bindir))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"multihost: FAIL: {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
