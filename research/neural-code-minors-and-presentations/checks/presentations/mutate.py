"""Check each specific rejection on a fresh copy of the valid certificate."""
import json
import sys
from copy import deepcopy
from pathlib import Path
from check import check


def test(data, reason, corrupt):
    bad = deepcopy(data)
    row = next(r for r in bad if r[:3] == [3, 1, 3])
    corrupt(bad, row)
    try:
        check(bad)
    except ValueError as e:
        if str(e) != reason:
            raise
        print("Rejected", reason)
    else:
        raise RuntimeError("accepted corruption " + reason)


if __name__ == "__main__":
    original = json.loads((Path(sys.argv[1]) if len(sys.argv) > 1 else
                           Path(__file__).with_name("lifts.json")).read_text())
    check(original)
    test(original, "identity", lambda d, r: r.__setitem__(4, list(range(8))))
    # Restore vertex 2 at {2,3}. Its new preimage lacks the intersection
    # with {1,2}, although the composite is still the given map.
    test(original, "h trunk", lambda d, r: r[4].__setitem__(6, 6))
    test(original, "factorization", lambda d, r: r.__setitem__(4, [0]*8))
    test(original, "wrong coordinate tests", lambda d, r: r[3].__setitem__(1, 3))
    test(original, "bad table", lambda d, r: r[4].pop())
    test(original, "duplicate or unexpected pair", lambda d, r: d.append(r))
    test(original, "missing pair", lambda d, r: d.pop())
