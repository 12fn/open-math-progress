#!/usr/bin/env python3
"""Exercise the standalone verifier on corrupt copies, in memory only."""
from pathlib import Path
import check

original = Path("certificate.txt").read_text(encoding="ascii")
check.inspect(original)  # the full unmutated run is a separate command
lines = original.splitlines()


def test(bad):
    if bad == original:
        raise RuntimeError("mutation did not change the input")
    try:
        check.verify(bad)
    except (ValueError, IndexError):
        return
    raise RuntimeError("accepted corrupted certificate")


count = 0
for pos, char in enumerate(original):
    if char in "LUMXK":
        for other in "LUMXK?":
            if other != char:
                test(original[:pos] + other + original[pos+1:])
                count += 1
print(f"PASS: rejected {count} changes to exclusion codes")
test(original.replace("8 4\n", "8 3\n"))
test("\n".join(lines[7:]))
test("\n".join(lines[:4] + lines[5:]))
test(original + "extra\n")
test(original.replace("R", ".", 1))
test(original.replace(".RR..RR.", "RR...RR.", 1))
print("PASS: rejected a duplicate case, a missing case, a missing row, "
      "extra data, a removed rook and a moved rook")
