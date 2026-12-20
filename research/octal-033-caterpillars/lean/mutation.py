"""Make a false entry in the first checked row, then require a kernel error."""
import subprocess
from replay import generate

for g in (12, 13, 14):
    # The first theorem has no dependencies on later rows. Keep this
    # same prefix before and after mutation so failures are diagnostic.
    src = generate(g).split(b"def r1_2", 1)[0] + b"end Proof\n"
    line = b"def r0_1 : Row := [0, full]"
    if src.count(line) != 1:
        raise SystemExit("missing row")
    bad = src.replace(line, b"def r0_1 : Row := [1, full]")
    args = ["lean", "-j1", "-DElab.async=false", "--stdin"]
    subprocess.run(args, input=src, check=True)
    p = subprocess.run(args, input=bad, capture_output=True)
    msg = p.stdout + p.stderr
    if p.returncode != 1 or b"(kernel)" not in msg or b"scan (options [none] r0_1" not in msg:
        raise SystemExit("unexpected result: " + repr(msg[:400]))
    print(f"G = {g}: original prefix passed, kernel rejected mutated r0_1")
