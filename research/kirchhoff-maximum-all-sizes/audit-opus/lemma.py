"""Test each step of proof.md sections 1-3 and 5 against conductances taken from matching counts.
The tree decomposition, charges and cut sums below are re-coded from the TEXT of proof.md."""
import sys, random
from fractions import Fraction as F
from cata import *

def analyse(nb, exact=False, star_centre=None):
    h = len(nb); H = h-1; n = 4*h+2
    V = faces(nb); E = edges(V); M, w = matching_multiplicities(n, E)
    p = {}
    for (u, v), x in w.items(): p[u, v] = p[v, u] = F(x, M)
    def node(c):
        if c == star_centre: return True
        x = nb[c]
        return len(x) == 3 or (len(x) == 2 and (sum(x)-2*min(x)) != 3)
    nodes = [c for c in range(h) if node(c)]
    def size(c, e):   # cells beyond edge e of c
        d, f = nb[c][e]; return 1+sum(size(d, g) for g in nb[d] if g != f)
    B = L = Tr = Q = F(0); charge = 0; seen = set(); lengths = {}; nlad = 0
    eps = 0 if exact else 1e-9
    def ce(x): return -((-x.numerator)//x.denominator)
    info = {}
    for c in nodes:
        par = (min(nb[c])) % 2 if nb[c] else 0
        ports = [par, par+2, par+4]; joins = [(q+1) % 6 for q in ports]
        assert all(e in ports for e in nb[c])
        jp = {p[V[c][j], V[c][(j+1) % 6]] for j in joins}; assert len(jp) == 1
        C = 1/jp.pop(); row = []
        for q in ports:
            a, b = V[c][q], V[c][(q+1) % 6]
            cols = [(a, b)]; k = 0; cur, e = c, q; end = None
            while e in nb[cur]:
                d, f = nb[cur][e]; k += 1
                if len(nb[d]) == 2 and not node(d) or len(nb[d]) == 1 and d != star_centre:
                    r = V[d]   # entering edge f, corners f (=b side) f+1 (=a side)
                    assert (r[f], r[(f+1) % 6]) == (cols[-1][1], cols[-1][0])
                    cols += [(r[(f+2) % 6], r[(f+5) % 6]), (r[(f+3) % 6], r[(f+4) % 6])]
                    cur, e = d, (f+3) % 6
                else: end = (d, f); break
            t = size(c, q) if q in nb[c] else 0
            l = (len(cols)-1)//2
            assert l == (k if end is None else k-1) and (t == k) == (end is None)
            U = 1/p[cols[0]]
            assert all(p[cols[2*i]] == 1/U for i in range(l+1)) and U <= k+2
            rails = [p[cols[j][0], cols[j+1][0]] for j in range(2*l)]
            assert rails == [p[cols[j][1], cols[j+1][1]] for j in range(2*l)]
            row.append((t, k, l, U, end is not None))
            key = frozenset([(c, q), end]) if end else (c, q)
            if key in seen: continue
            seen.add(key)
            m = 2*l+1; A = [[0]*m for _ in range(m)]
            for j, x in enumerate(rails):
                A[j][j] += x; A[j+1][j+1] += x; A[j][j+1] -= x; A[j+1][j] -= x
            for j in range(0, m, 2): A[j][j] += 2/U
            # G by rational elimination
            Gm = [list(map(F, r))+[F(i == j) for j in range(m)] for i, r in enumerate(A)]
            for i in range(m):
                q0 = Gm[i][i]; Gm[i] = [x/q0 for x in Gm[i]]
                for r in range(m):
                    if r != i and Gm[r][i]:
                        z = Gm[r][i]; Gm[r] = [x-z*y for x, y in zip(Gm[r], Gm[i])]
            tr = sum(Gm[i][m+i] for i in range(m))
            assert tr <= (2*l+1)*U/2+l                                       # (3)
            if star_centre is not None:
                x = l+1; assert tr <= F(2, 3)*x*U+U+x                         # (9)
            Lad = F(0); J = ce(n*(F((2*l+1)*(k+2), 2)+l))
            for j, x in enumerate(rails):
                d = 4*(H-t)+4+2*(j+1); Lad += d*(n-d)/(2*x)
                hi = F(l+2, l-j//2) if j % 2 == 0 else F(l+2-(end is None), j//2+1)
                assert 1/x <= hi
                J += ce(d*(n-d)*hi/2)
            L += Lad; Tr += tr; charge += J; assert Lad+n*tr <= J
        N = [4*r[0]+2 for r in row]; assert sum(N) == n
        P = N[0]*N[1]+N[0]*N[2]+N[1]*N[2]
        Chat = 1+(row[0][1]+1)*(row[1][1]+1)*(row[2][1]+1); assert C <= Chat
        W = [r[3]*(2 if r[4] and r[2] == 0 else 1) for r in row]
        wh = [(r[1]+2)*(2 if r[1] == 1 and r[0] > 1 else 1) for r in row]
        def Qf(W): return sum(N[i]*N[j]*(W[i]+W[j]+4*W[3-i-j]) for i in range(3) for j in range(i))/F(36)
        B += F(2, 3)*C*P; Q += Qf(W); charge += ce(F(2, 3)*Chat*P+Qf(wh))
    return dict(q=len(nodes), n=n, lo=B+L, hi=B+L+n*Tr+Q, charge=charge)

if __name__ == '__main__':
    table = dict(tuple(map(int, x.split())) for x in open('../bounds.txt'))
    hmax = int(sys.argv[1]); worst = 0; low = 1
    for h, lev in all_systems(hmax):
        if h < 3: continue
        top = 0; cnt = 0
        for key, nb in lev.items():
            q = sum(len(x) == 3 or (len(x) == 2 and (max(x)-min(x)) != 3) for x in nb)
            sc = next(c for c in range(h) if len(nb[c]) == 1) if q == 0 else \
                 next(c for c in range(h) if len(nb[c]) == 3 or (len(nb[c]) == 2 and max(nb[c])-min(nb[c]) != 3)) if q == 1 else None
            a = analyse(nb, star_centre=sc)
            K = index(nb, exact=h <= 7)[1]
            assert a['lo'] <= K <= a['hi'] <= a['charge'] if h <= 7 else float(a['lo']) < K*(1+1e-9) and K < float(a['hi'])*(1+1e-9)
            worst = max(worst, float(K/a['hi'])); low = min(low, float(a['lo']/K if h <= 7 else float(a['lo'])/K))
            if q >= 2: top = max(top, a['charge']); cnt += 1
        print('h', h, 'q>=2 systems', cnt, 'max charge by enumeration', top, 'author table', table.get(h),
              'K/hi max', round(worst, 5), 'lo/K min', round(low, 5), flush=True)
        if h >= 6: assert top == table[h]
    random.seed(7)
    for trial in range(60):
        h = random.randint(12, 22); nb = [{}]
        for _ in range(h-1):
            c = random.choice([c for c in (range(len(nb)) if random.random() < .3 else [len(nb)-1]) if legal(nb[c])] or [0]) \
                if legal(nb[-1]) or legal(nb[0]) else 0
            e = legal(nb[c])
            if not e:
                c = next(c for c in range(len(nb)) if legal(nb[c])); e = legal(nb[c])
            nb = add(nb, c, 3 if 3 in e and random.random() < .6 else random.choice(e))
        q = sum(len(x) == 3 or (len(x) == 2 and (max(x)-min(x)) != 3) for x in nb)
        if q < 2: continue
        a = analyse(nb); K = index(nb, exact=False)[1]
        assert float(a['lo']) < K < float(a['hi']) <= a['charge'] <= table[h], (h, nb)
    print('random larger trees ok')
