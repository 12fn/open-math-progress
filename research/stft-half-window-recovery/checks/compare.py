"""Runs the referee's program and ours on the same random signals.  Needs numpy, not in verify.sh.

  python3 compare.py N L SEED TRIALS        for example: python3 compare.py 16 4 101 2000

Seeds 101 to 105 are the referee's at N=16, L=4, and 201 to 204 at N=32, L=8.
Every line of the output counts signals by (referee's answer, our answer).
"""
import sys
from collections import Counter
from pathlib import Path

import numpy as np
import random_signals as ours

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'audit-opus'/'programs'))
import num as referee

N, L, seed, trials = map(int, sys.argv[1:5])
W = 2*L
B1, k, inr = referee.setup(N, L, W, 4*L, np.ones(W))
B2 = ours.patterns(N, L, W, np.ones(W))
flat = np.concatenate([B2.real.reshape(k, -1), B2.imag.reshape(k, -1)], 1)
assert np.abs(B1.T @ B1 - flat.T @ flat).max() < 1e-12     # both measure the same quantities

rng, count = np.random.default_rng(seed), Counter()
for _ in range(trials):
    x = rng.normal(size=N) + 1j*rng.normal(size=N)
    try:
        lam, tr, size, e0, e1, res, ok, _v = referee.solve(x, B1, inr)
        a = ('second' if lam > 1e-7 and tr < 1e-10 and size > 1e-4 else
             'unique' if e0 > -1e-11 and e1 > 1e-7 and res < 1e-10 and ok else 'undecided')
    except np.linalg.LinAlgError:
        a = 'undecided'
    xr, xi = ([int(v) for v in np.rint(part*2**ours.BITS)] for part in (x.real, x.imag))
    d = ours.decide(x, B2, False)
    b = d[0]
    if b == 'second':
        H, _r = ours.lift_back(x, d[1], d[2], B2, False)
        lam, t = ours.scale_down(x, H, d[2])
        b = 'second' if lam > 0 and ours.exact(N, L, W, xr, xi, t*H) else 'undecided'
    count[a, b] += 1
print(f'N={N} L={L} seed {seed}, {trials} signals, (referee, ours): '
      + ', '.join(f'({a}, {b}) {n}' for (a, b), n in sorted(count.items())))
