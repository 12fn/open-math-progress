"""Different paces, certified with interval arithmetic (mpmath.iv, 50 digits): the two-group example of proof.md 5.5 has at least
4 turns, and the construction gives at least 4(n-1) turns for n = 2, 3. Rates come from
S(t) = sum p_i exp(-(a_i/b_i) e^(b_i t)) and the density sum p_i h_i exp(-h_i/b_i)."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("usage: check_slopes_def.py")
from mpmath import iv, mp, mpf
iv.dps = 50; mp.dps = 50
def mu(G, t):
    t = iv.mpf(t); num = den = iv.mpf(0)
    for p, a, b in G:
        h = a*iv.exp(b*t); s = p*iv.exp(-h/b); num += h*s; den += s
    return num/den
def certify(G, ts, first=1):
    v = [mu(G, t) for t in ts]; sg = first
    for x, y in zip(v, v[1:]):
        assert bool(y.a > x.b) if sg > 0 else bool(y.b < x.a), "not certified: rise and fall do not alternate"
        sg = -sg
    return v
q = lambda s: iv.mpf(s)
G = [(q(1), q('0.0033'), q(1)), (q('0.0013'), q('0.000134'), q('1.25'))]
v = certify(G, ['5', '7.7224', '8.2019', '13.6923', '13.7060', '14'])
want = ('0.4889', '5.8588', '4.5139', '3626.3', '2961.6', '3968.5')       # the decimals printed in proof.md (cut off, not rounded)
for x, w in zip(v, want):
    u = mpf(10)**-len(w.split('.')[1]); assert mpf(w) <= x.a and x.b < mpf(w)+u, "printed decimals"
assert len(v) == 6; print("two groups, at least 4 turns certified:", [float('%.8g' % mpf(x.mid.a)) for x in v])
# construction of proof.md 5.5 with paces 1, 2, 3: rate of group i is K e^(it); log-weights at t = 0: K (0, e1, e1+e2)
def build(n, K, eps):
    G = []; lev = iv.mpf(0)
    for i in range(1, n+1):
        if i > 1: lev += q(eps[i-2])
        G.append((iv.exp(K*lev+iv.mpf(K)/i), iv.mpf(K), iv.mpf(i)))        # log(p_i S_i(0)) = K lev
    return G
def scan(G, lo, hi, N):
    d = 1; last = mpf(lo); vl = mu(G, last).mid; out = [last]
    for i in range(1, N+1):
        t = mpf(lo)+(mpf(hi)-lo)*i/N; w = mu(G, t).mid
        if (w > vl) != (d > 0): out.append(last); d = -d
        last, vl = t, w
    return out+[last]
built = 0
for n, K, eps in ((2, 20000, ['0.01']), (3, 400000, ['0.01', '0.0005'])):
    G = build(n, K, eps); ts = scan(G, -0.6, 0.6, 2400 if n == 2 else 6000)
    certify(G, ts); assert len(ts)-2 == 4*(n-1), "4(n-1) turns"; built += 1
    print("n", n, "different paces: certified turns", len(ts)-2)
assert built == 2; print("check_slopes_def: PASSED")
