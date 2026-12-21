"""Independent audit checker (Opus). Exact rationals; does not import project code."""
from fractions import Fraction as F
from itertools import product
import sys

perm = list(map(int, open('../cert/order.txt').read().split()))
assert sorted(perm) == list(range(16)) and len(perm) == 16
N = 16
# coordinate j: label at rank r is (perm[r]+4j) mod 16; rank r -> (4r+2)/64
pts = [[None]*4 for _ in range(N)]
for j in range(4):
    for r, p in enumerate(perm):
        lab = (p + 4*j) % 16
        assert pts[lab][j] is None
        pts[lab][j] = F(4*r+2, 64)
pts = [tuple(p) for p in pts]
assert len(set(pts)) == 16, "points not distinct"
for p in pts:
    for c in p: assert 0 <= c < 1

def in_arc(x, a, b):
    # closed arc from a counterclockwise to b on R/Z, a != b
    if a < b: return a <= x <= b
    return x >= a or x <= b

# ---- Part A: verify certificate rows with exact rationals, case-split (no mod trick)
lines = open('../cert/boxes.hex','rb').read().split(b'\n')
if lines and lines[-1] == b'': lines = lines[:-1]
assert len(lines) == 65536, len(lines)
min_gap = F(1)  # min distance from any endpoint to any sample coordinate on its axis
maxlen = F(0)
for m, line in enumerate(lines):
    assert len(line) == 16
    raw = bytes.fromhex(line.decode())
    box = [(F(raw[2*j],64), F(raw[2*j+1],64)) for j in range(4)]
    for j,(a,b) in enumerate(box):
        assert 0 <= a < 1 and 0 <= b < 1 and a != b, (m, j, a, b)
        L = (b - a) % 1
        assert 0 < L < 1
        maxlen = max(maxlen, L)
        for p in pts:
            d = min((p[j]-a) % 1, (a-p[j]) % 1, (p[j]-b) % 1, (b-p[j]) % 1)
            min_gap = min(min_gap, d)
    S = {i for i in range(N) if all(in_arc(pts[i][j], *box[j]) for j in range(4))}
    assert S == {i for i in range(N) if (m >> i) & 1}, f"row {m} wrong"
print("A: all 65536 certificate rows realize their mask exactly (Fraction arithmetic)")
print("   min endpoint-to-sample distance:", min_gap, " max arc length:", maxlen)

# ---- Part B: independent search, ignoring certificate. Per axis, all traces of closed
# arcs with distinct endpoints at arbitrary positions: endpoints only matter up to which gap
# (between consecutive distinct sample coords) or which sample coord they sit on.
# Two candidates per gap so both endpoints can share a gap (gives the empty trace).
def axis_traces(j):
    xs = sorted(set(p[j] for p in pts))
    cand = set(xs)
    for k in range(len(xs)):
        a, b = xs[k], xs[(k+1) % len(xs)]
        if b <= a: b += 1
        cand.add((a+(b-a)/3) % 1); cand.add((a+2*(b-a)/3) % 1)
    cand = sorted(cand)
    tr = set()
    for a in cand:
        for b in cand:
            if a == b: continue
            tr.add(sum(1 << i for i in range(N) if in_arc(pts[i][j], a, b)))
    return tr
reach = {(1 << N) - 1}
counts = []
for j in range(4):
    T = axis_traces(j)
    reach = {s & t for s in reach for t in T}
    counts.append(len(reach))
print("B: reachable counts", counts, "full power set:", reach == set(range(1 << N)))
assert reach == set(range(1 << N))
