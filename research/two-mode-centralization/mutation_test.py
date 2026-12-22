"""Negative tests on copies of the certificate. Requires only the standard library."""
import json
from copy import deepcopy
from pathlib import Path
from check import verify

original = json.loads(Path(__file__).with_name("certificate.json").read_text())
verify(original)


def reject(graph, key, index, replacement, reason):
    trial = deepcopy(original)
    trial[graph][key][index] = replacement
    try:
        verify(trial)
    except ValueError as e:
        if str(e) != reason:
            raise
    else:
        raise RuntimeError(f"accepted corrupted {graph} {key}[{index}]")
    print("Rejected", graph, key, index, reason)


reject("H", "parent", 2, 3, "balance")
reject("T", "parent", 4, 0, "rooted path and leaves (branch first)")
reject("T", "parent", 1, 4, "disconnected")
reject("H", "parent", 3, 5, "bipartition")
for name, bad in [("T", "2.49931017774075"), ("H", "2.70492602308368")]:
    trial = deepcopy(original)
    trial[name]["rho"] = [bad[:-1] + "0", bad]
    try:
        verify(trial)
    except ValueError as e:
        if str(e) != "root not bracketed":
            raise
    else:
        raise RuntimeError("accepted false bracket")
    print("Rejected", name, "false bracket")
    for i, value in enumerate(original[name]["scores"]):
        changed = value[:-1] + str((int(value[-1]) + 1) % 10)
        reject(name, "scores", i, changed, "score rounding")
