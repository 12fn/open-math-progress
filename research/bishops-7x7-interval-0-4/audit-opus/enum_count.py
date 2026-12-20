"""Independent exhaustive count (numpy, auditor-written). Colours are independent: a diagonal ray never
leaves its colour class. For each colour enumerate all 2^n subsets, histogram the 5-vector (h0..h4)
of vacant attack counts (blocking = number of nonempty rays), then convolve the two histograms
at (t,t,t,t,t) for t = 1..9."""
import numpy as np
from collections import Counter

N = 7
DIRS = [(1, 1), (1, -1), (-1, 1), (-1, -1)]


def colour_hist(p):
    cells = [(r, c) for r in range(N) for c in range(N) if (r + c) % 2 == p]
    idx = {s: i for i, s in enumerate(cells)}
    n = len(cells)
    masks = []
    for (r, c) in cells:
        rm = []
        for d in DIRS:
            m = 0
            r2, c2 = r + d[0], c + d[1]
            while 0 <= r2 < N and 0 <= c2 < N:
                m |= 1 << idx[(r2, c2)]
                r2 += d[0]; c2 += d[1]
            if m:
                rm.append(m)
        masks.append(rm)
    hist = Counter()
    CH = 1 << 21
    for start in range(0, 1 << n, CH):
        x = np.arange(start, min(start + CH, 1 << n), dtype=np.int64)
        h = np.zeros((5, x.size), dtype=np.int64)
        for i in range(n):
            vac = ((x >> i) & 1) == 0
            a = np.zeros(x.size, dtype=np.int64)
            for m in masks[i]:
                a += (x & m) != 0
            for k in range(5):
                h[k] += vac & (a == k)
        key = h[0] + 26 * (h[1] + 26 * (h[2] + 26 * (h[3] + 26 * h[4])))
        u, cnt = np.unique(key, return_counts=True)
        for kk, cc in zip(u.tolist(), cnt.tolist()):
            hist[kk] += cc
    out = {}
    for kk, cc in hist.items():
        v = []
        for _ in range(5):
            v.append(kk % 26); kk //= 26
        out[tuple(v)] = cc
    return out, n


if __name__ == '__main__':
    A, na = colour_hist(0)
    B, nb = colour_hist(1)
    print('even cells', na, 'profiles', len(A), 'total', sum(A.values()))
    print('odd cells', nb, 'profiles', len(B), 'total', sum(B.values()))
    for t in range(1, 10):
        pairs = 0; tot = 0
        for h, ca in A.items():
            g = tuple(t - x for x in h)
            if min(g) < 0:
                continue
            cb = B.get(g, 0)
            if cb:
                pairs += 1; tot += ca * cb
        print(f't={t} bishops={49-5*t} compatible_pairs={pairs} placements={tot}')
    # Check proof.md finite lemma from the auditor's histograms.
    for name, H, n in (('even', A, na), ('odd', B, nb)):
        k_of = lambda h: n - sum(h)
        minL = min(h[0] + h[1] for h in H if k_of(h) <= 3)
        row = [max(h[3] + 2 * h[4] for h in H if k_of(h) <= kk) for kk in range(4, 11)]
        print(name, 'min L for k<=3:', minL, ' max W for k<=4..10:', row)
    eqE = [h for h in A if na - sum(h) <= 10 and h[3] + 2 * h[4] == 19]
    print('even W=19,k<=10 all have Z=0,F>=7:', all(h[0] == 0 and h[4] >= 7 for h in eqE), len(eqE))
    eqO = [h for h in B if nb - sum(h) <= 4 and h[3] + 2 * h[4] == 2 and h[4] == 0]
    print('odd W=2,F=0,k<=4 have Z!=7:', all(h[0] != 7 for h in eqO), len(eqO))
