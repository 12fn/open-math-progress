"""Exact exhaustive maximisation over ALL catafusenes (lattice ones plus helicene-type overlaps)."""
import sys
from multiprocessing import Pool
from cata import *
def job(a): return a[0], index(a[1])
if __name__ == '__main__':
    hmax = int(sys.argv[1])
    known = [1,1,2,5,12,37,123,446,1689,6693]
    with Pool(3) as P:
        for h, lev in all_systems(hmax):
            assert len(lev) == known[h-1], (h, len(lev))
            if h <= 6:
                for nb in lev.values():
                    n = 4*h+2; E = edges(faces(nb)); assert brute(n, E) == matching_multiplicities(n, E)
            if h < 3: continue
            r = sorted(P.imap_unordered(job, lev.items(), 16), key=lambda x: -x[1][1])
            win = code(star_system(*balanced(h)))
            ties = sum(x[1][1] == r[0][1][1] for x in r)
            print('h', h, 'systems', len(r), 'winner is balanced', r[0][0] == win, 'ties', ties,
                  'M', r[0][1][0], 'max', r[0][1][1], '=', float(r[0][1][1]),
                  'second', r[1][0], float(r[1][1][1]), flush=True)
            assert r[0][0] == win and ties == 1
