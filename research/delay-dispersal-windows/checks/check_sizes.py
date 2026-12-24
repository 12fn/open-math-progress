# How large is the effect?  For every example: the ranges of delays with lambda > 1 and the extreme values of ln(lambda) in them,
# with 50-digit arithmetic (mpmath), compared within 0.5 percent with the list below,
# from which the table in README.md is rounded.  This program does not open README.md.  Not rigorous; the signs are certified elsewhere.
# usage: python3 check_sizes.py
import sys
if not __debug__: sys.exit('refusing to run under -O')
if sys.argv[1:]: print('usage: python3 check_sizes.py', file=sys.stderr); sys.exit(64)
import mpmath as mp
from certify2 import EXAMPLES, swap          # data only
mp.mp.dps = 50
def f(x): return eval_ratio(x) if isinstance(x, str) else mp.mpf(x.numerator) / x.denominator
def eval_ratio(s): a = s.split('/'); return mp.mpf(a[0]) / mp.mpf(a[1] if len(a) > 1 else 1)

def log_lambda(S, m, c, pi):
    n = len(m); S = [[f(x) for x in r] for r in S]; m, c, pi = ([f(x) for x in v] for v in (m, c, pi))
    W = [[S[i][j] * mp.sqrt(pi[j] / pi[i]) for j in range(n)] for i in range(n)]      # symmetric, because S_ij pi_j = S_ji pi_i
    assert max(abs(W[i][j] - W[j][i]) for i in range(n) for j in range(n)) < mp.mpf('1e-45')
    def r(t):
        g = [mp.sqrt(mp.exp(-a * t) * (1 + b * t)) for a, b in zip(m, c)]
        v = mp.log(max(mp.eigsy(mp.matrix(n, n) + mp.matrix([[W[i][j] * g[i] * g[j] for j in range(n)] for i in range(n)]), eigvals_only=True)))
        assert mp.isfinite(v); return v
    return r

def edge(r, a, b):                            # one sign change between a and b, bisection on a logarithmic scale
    sa = r(a) > 0; assert sa != (r(b) > 0)
    for _ in range(45):
        x = mp.sqrt(a * b)
        if (r(x) > 0) == sa: a = x
        else: b = x
    return a

def extreme(r, a, b, s):                      # largest value of s*r between a and b, golden section
    g = (mp.sqrt(5) - 1) / 2; x, y = b - g * (b - a), a + g * (b - a); u, v = s * r(x), s * r(y)
    for _ in range(45):
        if u > v: b, y, v = y, x, u; x = b - g * (b - a); u = s * r(x)
        else: a, x, u = x, y, v; y = a + g * (b - a); v = s * r(y)
    return s * max(u, v)

# number of the example: (edges of the ranges of survival), (extremes of ln lambda: growth, decline, growth, ...)
README = {
 '1': (['0.26992', '5.0214', '311.32'], ['0.568', '-0.291', '1.046']),
 '2': (['0.17045', '0.48431', '0.86336'], ['0.00627', '-0.00624', '0.00780']),
 '3': (['0.10919', '0.31961', '0.52705'], ['0.00163', '-0.00171', '0.00162']),
 '4': (['0.031788', '0.077941', '0.11663'], ['7.09e-6', '-7.01e-6', '8.51e-6']),
 '5': (['0.012737', '0.031462', '0.045146'], ['2.85e-7', '-2.99e-7', '3.06e-7']),
 '6': (['0.011030', '0.027479', '0.039142'], ['4.08e-7', '-4.60e-7', '4.61e-7']),
 '7': (['0.092590', '0.20886', '0.31472'], ['0.000244', '-0.000241', '0.000326']),
 '8': (['0.011030', '0.027479', '0.039142'], ['4.08e-7', '-4.60e-7', '4.61e-7']),
 '9': (['0.000075922', '0.00023687', '0.0049189', '0.074506', '0.081186'], ['7.12e-10', '-6.89e-10', '1.57e-7', '-6.17e-5', '1.03e-6']),
 'x': (['0.17606', '0.54278', '1.1560'], ['0.0373', '-0.0373', '0.0393']),
}
extra = ('x  two patches, m=(10,1), c=6.9216 in both, d=0.64707 (the example of simulate.py)', swap('0.64707'), ['10', '1'], ['6.9216'] * 2,
         ['0.0644', '0.3325', '0.8394', '2.31'], '+-+-', ['1/2', '1/2'])
for name, S, m, c, ts, want, pi in EXAMPLES + [extra]:
    r = log_lambda(S, m, c, pi); ts = [mp.mpf(t) for t in ts]; at = [r(t) for t in ts]
    assert ''.join('+' if v > 0 else '-' for v in at) == want, name
    e = [edge(r, a, b) for a, b in zip(ts, ts[1:])]; L = [ts[0] / 1000] + e
    x = [extreme(r, a, b, (-1) ** k) for k, (a, b) in enumerate(zip(L, L[1:]))]
    ee, xx = README[name[0]]
    for got, say in list(zip(e, ee)) + list(zip(x, xx)):
        assert abs(got / mp.mpf(say) - 1) < mp.mpf('0.005'), (name, mp.nstr(got, 8), 'the list says', say)
    assert len(e) == len(ee) and len(x) == len(xx)
    print(name); print('     lambda = 1 at t =', ', '.join(mp.nstr(v, 5) for v in e))
    print('     extremes of ln(lambda) :', ', '.join(mp.nstr(v, 3) for v in x), '| at the listed delays :', ', '.join(mp.nstr(v, 3) for v in at))
print('ALL SIZES AGREE WITH THE LIST BEHIND README.md')
