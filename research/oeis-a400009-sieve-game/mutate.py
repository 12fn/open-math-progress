"""Run under the same resource-limited scope as ./check. No solver needed."""
from pathlib import Path
import subprocess
import tempfile
import audit

original = "openings.txt"
summary = "extension.txt"


def changed(n, column):
    rows = Path(original).read_text().splitlines()
    values = list(map(int, rows[n-1].split()))
    # Column 1 is the root, column x >= 2 is the result of move x.
    values[column] ^= 1
    rows[n-1] = " ".join(map(str, values))
    return "\n".join(rows)+"\n"


with tempfile.TemporaryDirectory(dir=".") as scratch:
    scratch = Path(scratch).name
    examples = {}
    for n, col in [(66, 1), (76, 11), (68, 2), (7, 3)]:
        bad = Path(scratch) / f"row{n}-col{col}.txt"
        bad.write_text(changed(n, col))
        examples[bad] = n
        try:
            audit.verify(bad, summary)
        except ValueError:
            if (n, col) == (68, 2):
                raise RuntimeError("chosen deep mutation should preserve mex and winners")
        else:
            if (n, col) != (68, 2):
                raise RuntimeError(f"unexpected audit acceptance of {bad}")
    badtail = Path(scratch) / "tail.txt"
    badtail.write_text(Path(summary).read_text().replace("68 21 42", "68 21 43"))
    try:
        audit.verify(original, badtail)
    except ValueError as exc:
        if str(exc) != "extension mismatch":
            raise
    else:
        raise RuntimeError("mutated summary accepted")
    print("OK summary mutation rejected", flush=True)
    # Each file goes through the regular check entry point against one
    # independent replay, which is computed before the files are opened.
    run = subprocess.run(["./check", original, *examples], stdout=subprocess.PIPE, text=True)
    expect = [f"ACCEPT {original}"]+[f"REJECT {p} row {n}" for p, n in examples.items()]
    print(run.stdout, end="")
    if run.returncode != 1 or run.stdout.splitlines() != expect:
        raise RuntimeError("expected acceptance of original and rejection of each mutation")
