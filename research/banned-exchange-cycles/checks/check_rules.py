"""Finite sanity checks of the three rules and of the combinatorial step behind Theorem 4.
A: rules X, T, M: the profile pairs of proof.md are checked from the definitions for every status of unmentioned cycles.
B: n=4,5,6: rules + 'every arc lies in a legal cycle of length 2 or 3' + 'not an exception' is unsatisfiable (LRAT replayed).
usage: check_rules.py path/to/cadical"""
import sys, itertools, subprocess, tempfile, os
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from model import *
from check_usable import check_lrat, norm

def worst_falls(before, after, i, pos, neg):
    """for every status of the cycles not in pos or neg, the owner's worst core allotment falls (cores nonempty)"""
    assert is_improvement(before, after, i)
    pos, neg = set(pos), set(neg); assert not pos & neg
    free = [c for c in digraph_cycles(before, after) if c not in pos and c not in neg]
    for bits in itertools.product((0, 1), repeat=len(free)):
        legal_set = pos | {c for c, b in zip(free, bits) if b}; legal = lambda c: c in legal_set
        A, B = core(before, legal), core(after, legal)
        assert A and B
        assert max(rank(after, i, z[i]) for z in B) > max(rank(before, i, z[i]) for z in A)
    return len(free)

def rule_X(lp, lq, lr, ls):
    """C = p q and D = r s; p, r run from agent 0 to agent 1, q, s back; the numbers are interior agents"""
    n = 2+lp+lq+lr+ls; it = iter(range(2, n)); I = [[next(it) for _ in range(l)] for l in (lp, lq, lr, ls)]
    p, q, r, s = I; L = [[] for _ in range(n)]
    def path(u, inner, v):
        seq = [u]+inner+[v]; return list(zip(seq, seq[1:]))
    for seg in (path(0, p, 1), path(1, s, 0), path(0, r, 1), path(1, q, 0)):   # better arcs of 0 and 1 first
        for a, b in seg: L[a].append(b)
    before = [l[:] for l in L]; j = path(1, s, 0)[-1][0]; before[j].remove(0)
    return worst_falls(before, L, 0, [norm((0,*p,1,*q)), norm((0,*r,1,*s))], [norm((0,*p,1,*s))])
def rule_T(): return worst_falls([[1,2],[2],[1,0]], [[1,2],[0,2],[1,0]], 0, [(0,1,2),(0,2,1)], [(0,1),(1,2)])
def rule_M(k):
    after = [[(a+1) % k, (a-1) % k] for a in range(k)]; before = [l[:] for l in after]; before[k-1].remove(0)
    return worst_falls(before, after, 0, [norm((a, (a+1) % k)) for a in range(k)], [tuple(range(k))])

def closure(n):
    cy = all_cycles(n); ix = {c: k+1 for k, c in enumerate(cy)}; cl = set()
    arcs = [set(zip(c, c[1:]+c[:1])) for c in cy]; nx = [dict(a) for a in arcs]
    def walk(C, D, b, c):                      # C from b to c, then D from c to b
        w = [b]; u = C[b]
        while u != c: w.append(u); u = C[u]
        while u != b: w.append(u); u = D[u]
        return ix[norm(tuple(w))]
    for i, j in itertools.permutations(range(len(cy)), 2):
        S = set(cy[i]) & set(cy[j])
        if len(S) == 2 and not arcs[i] & arcs[j]:
            b, c = S; cl.add((-i-1, -j-1, walk(nx[i], nx[j], b, c))); cl.add((-i-1, -j-1, walk(nx[j], nx[i], b, c)))
    for t in itertools.combinations(range(n), 3):
        a, b, c = t; sw = [ix[(a,b)], ix[(a,c)], ix[(b,c)]]
        for u, v in itertools.combinations(sw, 2): cl.add((-ix[(a,b,c)], -ix[(a,c,b)], u, v))
    for c in cy:
        if len(c) % 2 == 0 and len(c) > 2: cl.add(tuple(-ix[norm((u, v))] for u, v in zip(c, c[1:]+c[:1]))+(ix[c],))
    out = sorted(cl)
    for a, b in itertools.permutations(range(n), 2):
        out.append(tuple(ix[c] for k, c in enumerate(cy) if len(c) <= 3 and (a, b) in arcs[k]))
    for fam in [set(cy)]+[{c for c in cy if h in c} for h in range(n)]: out.append(tuple(-ix[c] if c in fam else ix[c] for c in cy))
    return len(cy), out

if __name__ == "__main__":
    k = 0
    for l in itertools.product(range(3), repeat=4):
        if l[0] == l[2] == 0 or l[1] == l[3] == 0: continue      # a shared arc
        rule_X(*l); k += 1
    assert k == 64, k
    print("rule X: ", k, "shapes OK"); rule_T(); print("rule T: OK")
    for m in (4, 6, 8): rule_M(m)
    print("rule M: rings 4, 6, 8 OK")
    for n in (4, 5, 6):
        V, cl = closure(n)
        with tempfile.TemporaryDirectory() as d:
            f, p = os.path.join(d, "f.cnf"), os.path.join(d, "p.lrat")
            with open(f, "w") as h: h.write(f"p cnf {V} {len(cl)}\n"); h.writelines(" ".join(map(str, c))+" 0\n" for c in cl)
            assert subprocess.run([sys.argv[1], "-q", "--lrat=1", "--no-binary", f, p], capture_output=True).returncode == 20
            assert check_lrat(cl, p)
        print(f"combinatorial step, n={n}: {len(cl)} clauses, refutation VERIFIED")
