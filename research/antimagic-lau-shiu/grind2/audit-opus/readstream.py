"""Audit check of a large.cpp binary stream (format per RESULT.md), independent of streamcheck.cpp.
stdin: int32 LE: a,b,m, N matching labels, then per column j: N labels (u side) then N (v side).
Group order: copy-major then matching edge. Spoke (u_i,x_j) is in column j."""
import sys, array
from collections import Counter
raw = sys.stdin.buffer.read()
A = array.array('i'); A.frombytes(raw)
assert sys.byteorder == 'little'
a, b, m = A[0], A[1], A[2]; N = a*b; q = N*(2*m+1)
assert len(A) == 3 + q, (len(A), 3+q)
lab = A[3:]
# bijection
seen = bytearray(q+1)
for x in lab:
    assert 1 <= x <= q and not seen[x]
    seen[x] = 1
mt = lab[0:N]
us = [mt[r] for r in range(N)]; vs = [mt[r] for r in range(N)]
xs = [0]*(a*m)
for j in range(m):
    base = N + 2*N*j
    for r in range(N):
        lu = lab[base + r]; lv = lab[base + N + r]
        us[r] += lu; vs[r] += lv
        xs[(r//b)*m + j] += lu + lv
cols = set(us) | set(vs) | set(xs)
# properness: uv edges, u-x, v-x
for r in range(N):
    c = r//b
    assert us[r] != vs[r]
    for j in range(m):
        assert us[r] != xs[c*m+j] and vs[r] != xs[c*m+j]
print('stream', a, b, m, 'q', q, 'distinct sums', len(cols), sorted(cols) if len(cols) < 6 else '')
