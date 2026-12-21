"""Black-box tests. No verifier internals imported."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent
orig = (base/"cert/H.txt").read_text().splitlines()
with TemporaryDirectory(dir=base) as tmp:
    path = Path(tmp)/"H.txt"

    def test(rows, reason=None):
        path.write_text("\n".join(rows)+"\n")
        p = subprocess.run([sys.executable, str(base/"check.py"), str(path)],
                           capture_output=True, text=True)
        ok = (p.returncode == 0 and "PASS" in p.stdout if reason is None else
              p.returncode == 1 and p.stderr.startswith("REJECT "+reason))
        if not ok:
            raise RuntimeError((reason, p.stdout, p.stderr))
        print("accepted original" if reason is None else p.stderr.strip())

    test(orig)
    test(orig[:-1], "shape")
    for offset, label in [(0,"Bd"), (128,"dB")]:
        rows = [list(map(int, x.split())) for x in orig]
        # Preserve shape, symmetry, signs, diagonal and row bounds.
        i, j = 15, 80
        rows[offset+i][j] += 100
        rows[offset+j][i] += 100
        test([" ".join(map(str,row)) for row in rows], label+" drift 15,80")
        changed = orig.copy()
        changed[offset] = "1 " + changed[offset].split(" ",1)[1]
        test(changed, label+" diagonal")
