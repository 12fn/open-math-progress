"""Audit: (1) check the Section-1 identities on actual three-colour witnesses;
(2) check the margin formulas and inequality chains of Section 1 in exact rationals
    over a grid of (a,b,m) (they are polynomial identities; grid check is a sanity check
    complementing the hand verification in AUDIT.md)."""
import sys, os
from fractions import Fraction as F
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import label
from mycheck import build
n = 0
for a in range(2, 9, 2):
    for b in range(3, 10, 2):
        for m in range(2, 4*b):
            k, _ = label.result(a, b, m)
            if k != 3: continue
            _, rows = label.witness(a, b, m)
            edges = build(a, b, m, rows)
            w = {}
            for x, y, l in edges:
                w[x] = w.get(x, 0) + l; w[y] = w.get(y, 0) + l
            cols = sorted(set(w.values())); assert len(cols) == 3
            T = sum(cols); q = a*b*(2*m+1)
            t = [w[("x", c, 0)] for c in range(a)]
            assert all(w[("x", c, j)] == t[c] for c in range(a) for j in range(m))
            for c in range(a):
                pt = F(sum(rows[c*b+i][0] for i in range(b)), b)
                assert 2*b*pt == b*T - (b+m)*t[c]
            assert (m-b)*sum(t) == a*b*((2*m+1)*(q+1) - T)
            if m % 2: assert T % 2 == 0
            else: assert all((tc - T) % 2 == 0 for tc in t)
            n += 1
print('identities hold on', n, 'witnesses')
# margins
for a in range(2, 13, 2):
    for b in range(3, 40, 2):
        for m in range(2, 5*b):
            N = a*b; q = N*(2*m+1)
            X = lambda p: b*(q+1) - F(b, m)*(p - F(q+1, 2))
            pp = q - F(N-1, 2); pm = F(N+1, 2)
            Yp = F((m+1)*(2*q+1-N*(m+1)), 2); Ym = F((m+1)*(N*(m+1)+1), 2)
            assert X(pp) - Yp == F(N*((4*b-3*m-4)*m-1)+2*b-m-1, 2)
            assert Ym - X(pm) == F(N*(m+1)*(m+1-4*b)+m+1-2*b, 2)
            c = F(2*b, b+m); d = c - F(b, m)
            Llow = X(pp) - c*F(N-1, 2) - d*q; Hup = X(pm) + c*F(N-1, 2) + d*q
            if m < b:
                assert b*(q+1) - F(b*(q-1), 2*m) > Yp
            if m > b and 4*b-3*m >= 5:
                assert Llow > Yp, (a, b, m)
            if m >= 4*b:
                assert Hup < Ym, (a, b, m)
            if a == 2 and m == 4*b-1:
                assert Ym - X(pm) == b
            # how tight: does the bound also exclude any candidate? (should not, else classification would be stronger)
print('margin identities and Section-1 inequalities hold on grid')
