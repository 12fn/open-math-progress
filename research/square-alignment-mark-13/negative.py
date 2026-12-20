"""Check that a bad pixel and an invalid strip coefficient are detected."""
import os
from pathlib import Path
import tempfile
import independent
import verify

with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as temp:
    d = Path(temp)
    lines = (verify.CERT / "13.grid").read_text().splitlines()
    # Flip one of the ones to zero and recompute exact overlaps.
    lines[0] = "0" + lines[0][1:]
    counts = verify.compute(lines)
    peak = counts.pop((0, 0))
    verify.require(peak-max(counts.values()) < 58, "pixel mutation")
    rows = (verify.CERT / "strips").read_text().splitlines()
    k = 2 + int(rows[0])
    i, j, v = rows[k].split()
    rows[k] = f"{i} {j} {int(v)+1}"
    (d / "bad").write_text("\n".join(rows)+"\n")
    try:
        independent.check(d / "bad")
    except ValueError as e:
        if str(e) != "coefficient mismatch":
            raise
    else:
        raise AssertionError("failed to detect strip mutation")
    print("Negative controls passed for one pixel and one strip coefficient.")
