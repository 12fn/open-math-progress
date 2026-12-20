"""Check saved output against the construction, test intermediate sizes and damage."""
from pathlib import Path
import json
from math import isqrt
from check import identify
from construct import build
from replay import replay


def rejects(description, check):
    try:
        check()
    except ValueError as error:
        print(f"Rejected {description} ({error})")
        return
    raise AssertionError(f"accepted {description}")


def load(e):
    return json.loads(Path(f"cert/e{e}.json").read_text())


def main():
    for e in [0, 1, 2, 4, 5, 10, 35, 128, 1024]:
        if build(e) != load(e):
            raise AssertionError(f"constructor mismatch at e={e}")
    for e in range(129):
        rows = build(e)
        if e >= 2 and len(rows) > isqrt(53*(e-1)-1)+22:
            raise AssertionError("claimed bound exceeded")
        identify(rows, e)
    print("All saved boards matched, and the graph checks passed for e=0 through 128")
    rows = load(5)
    rejects("false exponent", lambda: identify(rows,4))
    altered = [list(r) for r in rows]
    # Relocate a black stone out of the vertical section of the first bend.
    altered[28][29],altered[26][30] = altered[26][30],altered[28][29]
    broken = ["".join(r) for r in altered]
    rejects("broken bend with counts preserved", lambda: identify(broken,5))
    cert = json.loads(Path("cert/strategy.json").read_text())
    rejects("missing comparisons", lambda: replay(rows,[]))
    rejects("unproved loss", lambda: replay(rows,[[0,0,5,"O",None]]))
    rejects("unproved win", lambda: replay(rows,[[0,0,5,"X",-1]]))
    rejects("impossible reply", lambda: replay(rows,cert[:1]+[[*cert[1][:4],0]]))


if __name__ == "__main__":
    main()
