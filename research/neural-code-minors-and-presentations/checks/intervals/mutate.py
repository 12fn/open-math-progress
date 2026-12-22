"""Negative tests use the same public checker as the positive test."""
import json
from copy import deepcopy
from check import CERT, check

good = json.loads(CERT.read_text())
check(good)
for name, change in [
    ("upper endpoint", lambda c: c["upper"].__setitem__(3, 7)),
    ("embedding", lambda c: c["lower_to_upper"].reverse()),
    ("base", lambda c: c["base"].pop()),
    ("missing representative", lambda c: c["additions"].pop(1)),
    ("repeated representative", lambda c: c["additions"].__setitem__(1, [4])),
    ("nonclosed representative", lambda c: c["additions"].__setitem__(1, [5])),
    ("rank counts", lambda c: c["profile"].__setitem__(2, 2)),
]:
    altered = deepcopy(good)
    change(altered)
    try:
        check(altered)
    except ValueError as err:
        print(f"Rejected {name} ({err})")
    else:
        raise SystemExit(f"checker accepted corruption of {name}")
