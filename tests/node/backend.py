"""Run the backend adapter cases and the long chain cases against a scripted Core."""
import subprocess

for suite in ("backend", "chain"):
    subprocess.run([".lake/build/bin/node-test", suite], check=True)
