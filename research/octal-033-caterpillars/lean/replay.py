"""Hash and kernel-check the full generated proof without writing it to disk."""
import os
os.environ["MIMALLOC_PURGE_DELAY"] = "0"
import hashlib
from pathlib import Path
import subprocess
import sys

def generate(g):
    data = subprocess.check_output([sys.executable, "generate.py", str(g)])
    hashes = {name: digest for digest, name in
              (line.split() for line in Path("SHA256SUMS").read_text().splitlines())}
    digest = hashlib.sha256(data).hexdigest()
    if hashes["proof"+str(g)] != digest:
        raise SystemExit("Wrong proof stream digest " + digest)
    print(f"G = {g}, {len(data)} bytes, SHA-256 {digest}", flush=True)
    return data

def check(g):
    data = generate(g)
    subprocess.run(["lean", "-j1", "-DElab.async=false", "--stdin"],
                   input=data, check=True)

if __name__ == "__main__":
    for arg in sys.argv[1:] or ["12", "13", "14"]:
        check(int(arg))
