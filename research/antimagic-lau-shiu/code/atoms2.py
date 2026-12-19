#!/usr/bin/env python3
"""Same necessary-condition filter as atoms.py, but using the symmetry between copies of equal type:
a union of atoms is described by, for each type t, how many copies contribute their path atom, their
first-spoke atom and their second-spoke atom (0..n_t each).  The test is identical to atoms.py
(atom sums are equal across copies of equal type), only faster.  Cross-checked against atoms.py."""
import sys, itertools
import numpy as np

def survivors(a, b, m, limit=None, verbose=False):
    q = a*b*(2*m+1); Q = q*(q+1)//2
    out = []
    d = max(2*b, m+1); ub = d*q - d*(d-1)//2
    for n0 in range(a, -1, -1):
        for n1 in range(min(n0, a-n0), -1, -1):
            n2 = a-n0-n1
            if n2 > n1 or n2 < 0: continue
            n = (n0, n1, n2)
            # count vectors: for each type t, (kp,k1,k2) in [0..n_t]^3
            rng = [range(n[t]+1) for t in range(3) for _ in range(3)]
            cv = np.array(list(itertools.product(*rng)), dtype=np.int64)
            sizes = np.array([b, b*m, b*m]*3, dtype=np.int64)
            K = cv @ sizes
            lo = K*(K+1)//2; hi = K*(2*q-K+1)//2
            cnt = 0
            den = a*b + (m-b)*n2
            for c0 in range(1, ub+1):
                for c1 in range(1, ub+1):
                    if c1 == c0 or (n0 == n1 and c1 < c0): continue
                    num = 2*Q - a*b*(c0+c1) - (m-b)*(n0*c0+n1*c1)
                    if den == 0:
                        if num != 0: continue
                        c2s = range(1, ub+1)
                    else:
                        if num % den: continue
                        c2s = [num//den]
                    for c2 in c2s:
                        if c2 < 1 or c2 > ub or c2 in (c0, c1): continue
                        if n1 == n2 and c2 < c1: continue
                        col = (c0, c1, c2); sums = []; ok = True
                        for t in range(3):
                            o = [col[k] for k in range(3) if k != t]
                            twoP = b*(o[0]+o[1]) - m*col[t]
                            if n[t] and (twoP % 2 or twoP <= 0): ok = False; break
                            P = twoP//2
                            sums += [P, b*o[0]-P, b*o[1]-P]
                        if not ok: continue
                        s = cv @ np.array(sums, dtype=np.int64)
                        if np.all((lo <= s) & (s <= hi)):
                            out.append((n, col)); cnt += 1
                            if limit and cnt >= limit: break
                    if limit and cnt >= limit: break
                if limit and cnt >= limit: break
            if verbose: print("   types", n, "survivors", cnt, flush=True)
    return out

if __name__ == "__main__":
    a, b, m = map(int, sys.argv[1:4]); lim = int(sys.argv[4]) if len(sys.argv) > 4 else None
    sv = survivors(a, b, m, lim, verbose=True)
    print(f"a={a} b={b} m={m} q={a*b*(2*m+1)}: {len(sv)} surviving (types,colours)" + (f" [limit {lim} per type vector]" if lim else ""))
    for x in sv[:6]: print("  ", x)
