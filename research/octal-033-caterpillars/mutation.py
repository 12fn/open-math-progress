"""Exercise the real checker on intact and damaged streams (no hash test)."""
import gzip
import subprocess

for target in ("12", "13", "14"):
    with gzip.open(target + ".bin.gz", "rb") as f:
        data = bytearray(f.read())
    def replay():
        return subprocess.run(["./check", target], input=data, capture_output=True)
    intact = replay()
    if intact.returncode != 0:
        raise SystemExit("Original failed: " + intact.stderr.decode())
    index = len(data) // 2
    data[index] ^= 1
    damaged = replay()
    msg = damaged.stderr.decode().strip()
    if damaged.returncode != 1 or not msg.startswith(f"REJECT wrong byte {index} at mask "):
        raise SystemExit("Expected rejection at changed byte, got " + repr(damaged))
    print(f"{target}: original passed, corruption caught: {msg}", flush=True)
