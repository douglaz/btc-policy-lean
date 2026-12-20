"""Measure the documented quick command, including Nix shell entry."""

import os
import signal
import subprocess
import sys
import time
from pathlib import Path


def run_bounded(args, root, seconds, grace=5):
    """Run in a process group of its own. On expiry ask the whole group to stop, so quick can
    clean up after itself, then kill what is left. Returns None for an expiry."""
    process = subprocess.Popen(args, cwd=root, start_new_session=True)
    try:
        return process.wait(timeout=seconds)
    except subprocess.TimeoutExpired:
        return None
    finally:
        for sent, wait in ((signal.SIGTERM, grace), (signal.SIGKILL, None)):
            if process.poll() is None or sent == signal.SIGKILL:
                try:
                    os.killpg(process.pid, sent)
                except ProcessLookupError:
                    break
                try:
                    process.wait(timeout=wait)
                except subprocess.TimeoutExpired:
                    pass


def main():
    root = Path(__file__).resolve().parents[1]
    started = time.monotonic()
    code = run_bounded((root / "tools/gate.sh", "quick", *sys.argv[1:]), root, 120)
    if code is None:
        print("quick measurement: exceeded the 120-second deadline", file=sys.stderr)
        return 1
    seconds = time.monotonic() - started
    print(f"quick measurement: {seconds:.3f}s (exit {code})")
    return code if seconds <= 120 else 1


if __name__ == "__main__":
    raise SystemExit(main())
