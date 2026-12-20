"""Black-box negative tests. Keep temporary input under checks/."""
import copy
import json
import subprocess
import sys
from tempfile import NamedTemporaryFile

with open("checks/cert.json") as cert:
    original = json.load(cert)


def test(data, expected=None):
    with NamedTemporaryFile("w", dir="checks", suffix=".json") as f:
        json.dump(data, f)
        f.flush()
        run = subprocess.run([sys.executable, "checks/check.py", f.name],
                             capture_output=True, text=True)
    if expected is None:
        if run.returncode != 0:
            raise RuntimeError(run.stderr)
    elif run.returncode == 0 or ("ValueError: "+expected) not in run.stderr:
        raise RuntimeError("wrong behavior for "+expected+"\n"+run.stdout+run.stderr)


test(original)
for key in ["M_floor_14", "r_floor_18"]:
    bad = copy.deepcopy(original)
    bad[key] += 1
    test(bad, "bad floor at "+key[0])
for key in original["gaps_floor_9"]:
    bad = copy.deepcopy(original)
    bad["gaps_floor_9"][key] -= 1
    test(bad, "bad floor at "+key)
    del bad["gaps_floor_9"][key]
    test(bad, "missing "+key)
print("OK: accepted original, rejected altered radical, value, and each changed or deleted gap")
