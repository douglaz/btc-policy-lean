"""Scan a stopped process's backed writable pages for marker bytes."""

from contextlib import contextmanager
from itertools import groupby
import os
from pathlib import Path
import signal
from struct import iter_unpack


def boxed(data):
    """The bytes as a boxed Lean Array UInt8 holds them (ByteArray.data)."""
    return b"".join((2 * byte + 1).to_bytes(8, "little") for byte in data)


def has_contents(entry):
    word, = entry
    present = word & (1 << 63)
    swapped = word & (1 << 62)
    guard = word & (1 << 58)
    return bool(present or (swapped and not guard))


@contextmanager
def stopped(pid):
    # SIGSTOP delivery is asynchronous. The maps and pagemap snapshots are meaningful
    # only after the parent observes the completed group stop.
    os.kill(pid, signal.SIGSTOP)
    try:
        _, status = os.waitpid(pid, os.WUNTRACED)
        if not os.WIFSTOPPED(status) or os.WSTOPSIG(status) != signal.SIGSTOP:
            raise ValueError("heap scan: child exited before its group stop")
        yield
    finally:
        try:
            os.kill(pid, signal.SIGCONT)
        except ProcessLookupError:
            pass


def proc_read(file, size, offset):
    try:
        data = os.pread(file.fileno(), size, offset)
    except OSError as error:
        raise OSError(error.errno, f"pread {file.name} at {offset:#x} for {size} bytes: {error.strerror}") from error
    if len(data) != size:
        raise OSError(f"short pread {file.name} at {offset:#x}: expected {size} bytes, read {len(data)}")
    return data


def proc_open(path):
    try:
        return path.open("rb", buffering=0)
    except OSError as error:
        raise OSError(error.errno, f"open {path}: {error.strerror}") from error


def locked_mappings(smaps, flags=("lo",)):
    """The address ranges of the mappings with locked pages, from a smaps listing."""
    ranges, current = set(), None
    for line in smaps.splitlines():
        head = line.split(maxsplit=1)[0] if line.strip() else ""
        if "-" in head and not head.endswith(":"):
            current = head
        elif head == "VmFlags:" and set(flags).issubset(line.split()[1:]):
            ranges.add(current)
    return ranges


def scan(pid, patterns, locked=None, flags=("lo",)):
    """The pattern names found in backed writable pages, and the count of writable mappings.
    With a set `locked`, matches in mappings with the required kernel flags go there."""
    proc = Path("/proc") / str(pid)
    overlap = max(len(marker) for values in patterns.values() for marker in values) - 1
    found = set()
    count = 0
    page_size = os.sysconf("SC_PAGE_SIZE")
    with stopped(pid), proc_open(proc / "mem") as memory, proc_open(proc / "pagemap") as pages, \
            proc_open(proc / "maps") as maps:
        try:
            mappings = maps.read().decode().splitlines()
            pinned = set() if locked is None else locked_mappings((proc / "smaps").read_text(), flags)
        except OSError as error:
            raise OSError(error.errno, f"read {maps.name}: {error.strerror}") from error
        for mapping in mappings:
            addresses, permissions, *_ = mapping.split(maxsplit=5)
            if permissions[1] != "w":
                continue
            count += 1
            names = locked if addresses in pinned else found
            offset, end = (int(address, 16) for address in addresses.split("-"))
            tail = b""
            while offset < end:
                # Guard slots and untouched demand-zero pages have no data.
                # Treat a failed or incomplete read of any backed page as a scan failure.
                size = min((end - offset) // page_size, 4096) * 8
                backing = proc_read(pages, size, offset // page_size * 8)
                for backed, entries in groupby(iter_unpack("=Q", backing), has_contents):
                    length = sum(1 for _ in entries) * page_size
                    if backed:
                        data = proc_read(memory, length, offset)
                        data = tail + data
                        for name, values in patterns.items():
                            if any(marker in data for marker in values):
                                names.add(name)
                        tail = data[-overlap:]
                    else:
                        tail = b""
                    offset += length
    if not count:
        raise ValueError("heap scan: child has no writable mappings")
    return found, count
