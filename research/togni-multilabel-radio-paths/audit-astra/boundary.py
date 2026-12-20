#!/usr/bin/env python3
"""Verify the specific even-k certificates and recompute the finite-n constants.
Usage: python3 boundary.py [k [file]]. No project modules or third-party packages.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
# These specify the claims being tested. No window counts or potentials as inputs.
# k -> c, p, q, claimed Phi, claimed wmax
CLAIM = {2: (3, 10, 3, 8, 6), 4: (8, 33, 4, 74, 26), 6: (16, 131, 8, 437, 71)}


class Rejection(ValueError):
    pass


def check(test, message):
    if not test:
        raise Rejection(message)


def integer(word):
    if not re.fullmatch(rb"-?[0-9]+", word):
        raise Rejection("non-decimal field")
    try:
        return int(word)
    except ValueError as err:
        raise Rejection("integer conversion") from err


def geometry(k, c):
    r = k // 2
    offsets = [(i, j) for i in range(-r, r+1) for j in range(-r, r+1)
               if abs(i) + abs(j) <= r]
    s = len(offsets)
    check(s == ((k + 1)**2 + 1)//2, "ball size")
    weights = [sum(y + j < c for i, j in offsets) for y in range(c+r+1)]
    check(weights.pop() == 0, "weight cutoff")
    return s, weights


def parse(blob, k, weights):
    R = len(weights)
    lines = blob.splitlines()
    check(len(lines) >= 2, "short file")
    h = lines[0].split()
    check(len(h) == 9+R and h[:9:2] == [b"k", b"rows", b"p", b"q", b"weights"],
          "bad header")
    K, rows, p, q = map(integer, h[1:9:2])
    check((K, rows) == (k, R), "wrong dimensions")
    check(q > 0, "denominator")
    check(list(map(integer, h[9:])) == weights, "weights disagree with cells")
    t = lines[1].split()
    check(len(t) == 2 and t[0] == b"states", "missing state count")
    check(integer(t[1]) == len(lines)-2, "record count")
    phi = {}
    for line in lines[2:]:
        fields = line.split()
        check(len(fields) == k+1, "state arity")
        state = 0
        for word in reversed(fields[:-1]):
            mask = integer(word)
            check(0 <= mask < 1 << R, "mask out of range")
            state = (state << R) | mask
        check(state not in phi, "duplicate state")
        phi[state] = integer(fields[-1])
    return p, q, phi


def packings(k, R):
    """Independent subsets of a conflict graph on individual cells.

    Bit x*R+y represents (x,y). At each node emit the current subset, then
    choose its next bit, in increasing order, removing all conflicting cells.
    The least new bit of any nonempty extension selects one unique child.
    """
    size = (k+1)*R
    coords = [divmod(i, R) for i in range(size)]
    conflicts = [sum(1 << j for j, (u, v) in enumerate(coords)
                     if abs(x-u) + abs(y-v) <= k) for x, y in coords]

    def visit(chosen, remaining):
        yield chosen
        while remaining:
            b = remaining & -remaining
            remaining ^= b
            yield from visit(chosen | b, remaining & ~conflicts[b.bit_length()-1])
    yield from visit(0, (1 << size)-1)


def verify(k, blob):
    c, target_p, target_q, target_range, target_max = CLAIM[k]
    r = k//2
    s, w = geometry(k, c)
    R = len(w)
    p, q, phi = parse(blob, k, w)
    low = (1 << (R*k))-1
    seen = set()
    wt = {}
    slacks = Counter()
    for board in packings(k, R):
        src = board & low
        dst = board >> R
        last = board >> (R*k)
        if src not in phi or dst not in phi:
            raise Rejection(f"missing valid state on board {hex(board)}")
        # Every state extends to a board by appending the empty column.
        if last == 0:
            seen.add(src)
        if last not in wt:
            wt[last] = sum(a for i, a in enumerate(w) if last >> i & 1)
        slack = phi[dst] - phi[src] + p - q*wt[last]
        if slack < 0:
            raise Rejection(f"negative slack {slack} on board {hex(board)}")
        slacks[slack] += 1
    check(len(seen) == len(phi), "extraneous state")
    check((p,q) == (target_p,target_q), "different p,q from claim")
    spread = max(phi.values()) - min(phi.values())
    wmax = max(wt.values())
    check((spread, wmax) == (target_range,target_max), "different Phi,wmax from claim")
    cb = k*(wmax - F(p,q)) + F(spread,q)
    omega = R - F(p,q)
    # Recompute by substituting H = sm-1 into
    # uncovered in two ends minus total uncovered. Should be delta*n - E.
    def shortfall(m,n):
        h = s*m-1
        return 2*((n+k)*R - F(p,q)*n - cb) - ((n+k)*(h+k) - s*m*n)
    e2 = -shortfall(2,0)
    delta = shortfall(2,1)+e2
    slope = -shortfall(3,0)-e2
    intercept = e2-2*slope
    check(delta == 2*omega-k+1 and delta > 0, "no positive margin")
    check(s-1 < 2*c <= 2*s-1, "minimum m")
    first_slope = slope / delta
    first_const = intercept // delta + 1
    check(first_slope.denominator == 1, "nonintegral threshold slope")
    return dict(k=k, s=s, c=c, R=R, p=p, q=q, weights=w, columns=len(wt),
                states=len(seen), windows=sum(slacks.values()), tight=slacks[0],
                min_slack=min(slacks), max_slack=max(slacks), Phi=spread, wmax=wmax,
                omega=str(omega), Cb=str(cb), E=f"{slope}m + {intercept}",
                delta=str(delta), first_n=f"{first_slope}m + {first_const}",
                first_n_m2=int(2*first_slope+first_const))


def path(k):
    return ROOT/"cert"/f"k{k}_bottom.cert"


if __name__ == "__main__":
    if len(sys.argv) > 3:
        sys.exit(__doc__)
    for k in ([int(sys.argv[1])] if len(sys.argv) > 1 else [4, 6]):
        source = Path(sys.argv[2]) if len(sys.argv) == 3 else path(k)
        blob = source.read_bytes()
        print(source.name, sha256(blob).hexdigest())
        try:
            print("PASS", verify(k, blob))
        except Rejection as err:
            sys.exit("FAIL " + str(err))
