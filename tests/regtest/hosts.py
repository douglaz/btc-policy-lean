"""Network-separated hosts for the regtests.

`Net` gives the run's own network namespace a bridge and one nested namespace per host. A veth
pair joins each host to the bridge, and each host has its own loopback and one routable
address. The harness keeps the bridge's address: it is the coordinator, the escape wallet and
the capture point, and it switches every frame between two hosts. With `ipv6`, every host and
the harness also has a unique local IPv6 address, and every host a name for a hosts file.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / "node")]
from federation import NET, in_thread, loopback_up

SUBNET, SUBNET6 = "10.25.0.", "fd25::"
HARNESS = SUBNET + "254"
BRIDGE = "br0"


def ip(*arguments, inside=None):
    command = [shutil.which("ip"), *arguments]
    subprocess.run(inside.wrap(command) if inside else command, env={}, check=True, capture_output=True, timeout=30)


class Host:
    """One nested network namespace: its own loopback, and `address` on the bridge."""

    def __init__(self, index, ipv6=False):
        self.index, self.address, self.port = index, f"{SUBNET}{index + 1}", f"h{index}"
        self.address6, self.name = f"{SUBNET6}{index + 1}", f"node{index}.vault.test"

        def create():
            os.unshare(NET)
            return os.open("/proc/thread-self/ns/net", os.O_RDONLY)

        self.net = in_thread(create)
        ip("link", "add", self.port, "type", "veth", "peer", "name", "eth0", "netns", self.path)
        ip("link", "set", self.port, "master", BRIDGE, "up")
        # An address added without duplicate detection is usable at once.
        more = [("addr", "add", f"{self.address6}/64", "dev", "eth0", "nodad")] if ipv6 else []
        for arguments in (("link", "set", "lo", "up"), ("addr", "add", f"{self.address}/24", "dev", "eth0"),
                          *more, ("link", "set", "eth0", "up")):
            ip(*arguments, inside=self)

    @property
    def path(self):
        return f"/proc/{os.getpid()}/fd/{self.net}"

    def wrap(self, command):
        return [shutil.which("nsenter"), f"--net={self.path}", *map(str, command)]

    def call(self, work, *args, **named):
        """Run `work` with sockets opened inside this host."""
        def inside():
            os.setns(self.net, NET)
            return work(*args, **named)
        return in_thread(inside)

    def cable(self, up):
        """Plug or unplug this host's end of the bridge."""
        ip("link", "set", self.port, "up" if up else "down")


class Net:
    def __init__(self, count=5, ipv6=False):
        loopback_up()
        ip("link", "add", BRIDGE, "type", "bridge", "forward_delay", "0")
        ip("addr", "add", f"{HARNESS}/24", "dev", BRIDGE)
        if ipv6:
            ip("addr", "add", f"{SUBNET6}fe/64", "dev", BRIDGE, "nodad")
        ip("link", "set", BRIDGE, "up")
        self.home = os.open("/proc/thread-self/ns/net", os.O_RDONLY)
        self.hosts = [Host(index, ipv6) for index in range(count)]
