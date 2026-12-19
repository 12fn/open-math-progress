"""Black-box negative tests on private copies. No shared generator or checker code."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
valid = here / "certificates"


def run(path):
    return subprocess.run([sys.executable, here/"check_certificates.py", path],
                          text=True, capture_output=True)


if run(valid).returncode != 0:
    raise SystemExit("baseline failed")
for test in ("coefficient", "conjugation", "omission", "extra site", "truncation"):
    with tempfile.TemporaryDirectory(dir=here) as temp:
        root = Path(temp)
        z = json.loads((valid / "z4.json").read_text())
        s = json.loads((valid / "s3x2.json").read_text())
        if test == "coefficient":
            line = z[40][40]
            z[40][40] = line[:40] + str((int(line[40])+1) % 4) + line[41:]
            expected = "Z4 diagram differs at time 40"
        elif test == "conjugation":
            s[1][0][-1] = "120"
            expected = "S3xS3 diagram differs at time 1"
        elif test == "omission":
            s[100].pop()
            expected = "S3xS3 diagram differs at time 100"
        elif test == "extra site":
            s[67].append([1, 500, -800, "102"])
            expected = "S3xS3 diagram differs at time 67"
        else:
            z.pop()
            expected = "need Z4 times 0 through 40"
        (root/"z4.json").write_text(json.dumps(z))
        (root/"s3x2.json").write_text(json.dumps(s))
        res = run(root)
        if res.returncode != 1 or res.stderr.strip() != "REJECT " + expected:
            raise SystemExit(f"{test}: unexpected response {res!r}")
        print("PASS", test, "rejected")
