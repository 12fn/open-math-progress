"""Reconstruct the recipe in PROOF.md. All placements use (label, row, column).
Read only the printed repair choices and the sixteen finite witnesses as data.
"""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent / "PROOF.md"
BASE = HERE.parent / "base.txt"


def repair_table():
    """Read every triple and check the displayed D-c in Section 5."""
    result = {}
    field = re.compile(r"(UL|UR|LR):(\d+):(\d+)→D(?:−(\d+))?")
    for line in PROOF.read_text(encoding="utf-8").splitlines():
        if not re.match(r"^\| (?:−1|[0123]) \| (?:odd|even) \|", line):
            continue
        d, parity, *entries = [s.strip() for s in line.strip("|").split("|")]
        assert len(entries) == 2
        for odd_k, cell in enumerate(entries):
            key = (int(d.replace("−", "-")), int(parity == "odd"), odd_k)
            assert key not in result
            result[key] = []
            if cell == "none":
                continue
            for item in cell.split(", "):
                m = field.fullmatch(item)
                assert m, item
                corner, t, o, cost = m.groups()
                assert int(cost or "0") == int(t) + int(o), item
                result[key].append((corner, int(t), int(o)))
    expected = {(d, b, a) for d in range(-1, 4) for b in (0, 1)
                for a in (0, 1) if d >= 0 or b}
    assert set(result) == expected
    return result


def bases():
    rows = [tuple(map(int, line.split())) for line in BASE.read_text().splitlines()]
    assert all(len(row) == 3 for row in rows)
    result = {}
    i = 0
    while i < len(rows):
        N, n, size = rows[i]
        i += 1
        assert N >= n >= 2 and size > 0 and i + size <= len(rows)
        assert (N, n) not in result
        result[N, n] = rows[i:i + size]
        i += size
    assert i == len(rows) and len(result) == 16
    return result


def parameters(N, n):
    assert N >= n >= 2
    k = (n + 1) // 2
    d = N - 2*k
    x = (N - int(d < 4)) // 2
    return k, d, x


def pattern(N, n):
    """Use distances to the left corners for A,B and to the right for C.
    Keep even redundant needed labels. Do not filter on the label bound D.
    """
    k, d, x = parameters(N, n)
    D = N + n - 2
    keep, lost = [], []
    # index > D+1 cannot be needed as 2i-2 > D >= all line maxima
    for i in range(D + 2):
        for kind, value, r, c in (
            ("A", 3*i+1, k-1, x+i),
            ("B", 3*i+2, k, x+i+1),
            ("C", 3*i, k-1+i%2, x-1-i),
        ):
            if not value:
                continue
            h = N-1-c if kind == "C" else c
            if value > h + max(r, n-1-r):
                continue
            if 0 <= c < N:
                keep.append((value, r, c))
            else:
                lost.append((kind, i, value, r, c))
    return keep, lost


def missing_lines(N, n, lost):
    """Compute the two corner distances minus the radius, even outside the grid."""
    for kind, i, value, r, c in lost:
        side = "R" if kind == "C" else "L"
        col = N - 1 if side == "R" else 0
        for half, row in [("U", 0), ("L", n - 1)]:
            t = abs(row - r) + abs(col - c) - value
            if t >= 0:
                yield half + side, t


def repair(N, n, entry):
    corner, t, offset = entry
    row = 0 if corner == "LR" else n-1
    col = N-1-offset if corner == "UL" else offset
    return (N+n-2-t-offset, row, col)


def raw(N, n, table):
    """The recipe before any small exceptions, including an extrapolation to K<8."""
    k, d, x = parameters(N, n)
    keep, lost = pattern(N, n)
    entries = [] if d >= 4 else table[d, n % 2, k % 2]
    return keep + [repair(N, n, entry) for entry in entries]
