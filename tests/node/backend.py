"""Run the backend adapter cases against a fake Core."""
import subprocess

subprocess.run([".lake/build/bin/node-test", "backend"], check=True)
