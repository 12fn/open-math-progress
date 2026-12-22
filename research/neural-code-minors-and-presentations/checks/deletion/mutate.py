"""Use the real verifier in a fresh process on good and damaged files."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
good = (root / "certificate.txt").read_text()
with TemporaryDirectory(dir=root) as tmp:
    path = Path(tmp) / "input.txt"
    def test(data, reason):
        path.write_text(data)
        r = run([sys.executable, "-O", str(root / "check.py"), str(path)],
                capture_output=True, text=True)
        if reason is None:
            if r.returncode or "PASS" not in r.stdout:
                raise RuntimeError(r.stderr)
        elif not r.returncode or "ValueError: "+reason not in r.stderr:
            raise RuntimeError(f"unexpected result {r.stdout} {r.stderr}")
    test(good, None)
    for old, new, reason in [
        ("235", "234", "incorrect generators"),
        ("extra 1279", "extra 1278", "incorrect generators"),
        ("K 127/1279", "K 12/127", "illegal pair"),
        ("L 28/128", "L 2/12", "illegal pair"),
        ("B 127/1279", "B 129/1279", "illegal pair"),
        (" 3/36\n", "\n", "wrong endpoint"),
        (" 1/18\n", "\n", "wrong endpoint"),
        (" 6/46\n", "\n", "wrong endpoint"),
    ]:
        test(good.replace(old, new, 1), reason)
        print("rejected", repr(old), "->", repr(new), reason)
