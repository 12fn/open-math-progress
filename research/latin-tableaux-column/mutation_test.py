"""Negative controls. Invoke the verifier as a separate process on in-memory edits."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
original = json.loads((here / "certificates/box4.json").read_text())


def run(data):
    return subprocess.run([sys.executable, str(here / "check.py"), "-"],
                          input=json.dumps(data), text=True, capture_output=True)


def reject(data, reason):
    proc = run(data)
    if proc.returncode != 1 or not proc.stderr.startswith("REJECT: " + reason):
        raise RuntimeError((reason, proc.returncode, proc.stdout, proc.stderr))
    print("PASS: rejected mutation (" + reason + ")")


def sample():
    data = deepcopy(original)
    return data, next(pairs for shape, pairs in data if shape == [2])


if __name__ == "__main__":
    run(original).check_returncode()
    data, examples = sample()
    examples[0][1][-1][0] = 2
    reject(data, "bad row permutation")
    data, examples = sample()
    examples[1][1] = examples[0][1]
    reject(data, "repeated image")
    data, examples = sample()
    # Still Latin and injective, but associated with the wrong inputs.
    examples[0][1], examples[1][1] = examples[1][1], examples[0][1]
    reject(data, "incorrect inverse")
    data, examples = sample()
    examples.pop()
    reject(data, "incomplete domain")
    reject(original[:-1], "missing partition")
