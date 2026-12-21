"""Compare literal genome samples (uniform / one chromosome) with exact Ewens(1/2) Feller samples at same n."""
import sys, math
import numpy as np
from scipy import stats
sys.path.insert(0, '.')
from analyze import stats_from_counts, summ
for n in map(int, sys.argv[1:]):
    F = stats_from_counts(np.loadtxt(f'feller_{n}.txt', dtype=np.int64), n)
    print(f'== n={n}')
    for md, name in ((0, 'uniform'), (1, 'h=1')):
        try: c = np.loadtxt(f'lit{md}_{n}.txt', dtype=np.int64)
        except OSError: continue
        S = stats_from_counts(c, n)
        for k in (2, 3, 4, 5):
            r = stats.ks_2samp(S[k], F[k])
            print(f' {name:7s} N={len(c):6d} k={k}: {summ(S[k])} | Ewens {summ(F[k])} | KS={r.statistic:.4f} p={r.pvalue:.3f}')
