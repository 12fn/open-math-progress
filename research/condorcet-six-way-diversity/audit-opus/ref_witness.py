"""Given rule systems (colex triple order, digit = never-condition code shared with ref_search), build
D_f = all permutations of [n] obeying every ban (a Condorcet domain by construction, since each triple
satisfies a never-condition), and report min over k-sets of |D_f|_S|.  This gives a LOWER bound
M_k(n) >= that min.  Usage: ref_witness.py file n k"""
import sys
from itertools import combinations, permutations
NC = [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def main(fn, n, k):
    T = [(a,b,c) for c in range(n) for b in range(c) for a in range(b)]
    best = -1
    for line in open(fn):
        dig = line.split()[0]
        bans = [(t, t[NC[int(d)][0]], NC[int(d)][1]) for t, d in zip(T, dig)]
        D = []
        for p in permutations(range(n)):
            pos = {x:i for i,x in enumerate(p)}
            ok = True
            for t, x, q in bans:
                if sum(pos[y] < pos[x] for y in t) == q: ok = False; break
            if ok: D.append(p)
        m = min(len({tuple(x for x in p if x in S) for p in D}) for S in map(set, combinations(range(n), k)))
        best = max(best, m)
    print(f'witness n={n} k={k}: best min projection over listed systems = {best}')
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
