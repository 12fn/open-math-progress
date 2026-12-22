"""Run each damaged object through the same verifiers, requiring the expected failure."""
from copy import deepcopy
import json
from check import ROOT, check_loads, check_schedules


def test(fn, original, path, delta, reason):
    damaged = deepcopy(original)
    node = damaged
    for k in path[:-1]:
        node = node[k]
    node[path[-1]] += delta
    try:
        fn(damaged)
    except ValueError as error:
        if str(error) != reason:
            raise
        print("rejected", path, "because of", reason)
        return
    raise RuntimeError(f"accepted mutation at {path}")


if __name__ == "__main__":
    loads = json.loads((ROOT / "loads.json").read_text())
    schedules = json.loads((ROOT / "schedules.json").read_text())
    check_loads(loads)
    check_schedules(schedules)
    test(check_loads, loads, ["rows",0,1,0], 1, "stationarity")
    test(check_loads, loads, ["rows",1,2,0], 1, "stationary throughput")
    test(check_loads, loads, ["gap",0], -1, "gap")
    test(check_schedules, schedules, [0,1], 1, "maximum or multiplicity")
    test(check_schedules, schedules, [6,2], -1, "maximum or multiplicity")
