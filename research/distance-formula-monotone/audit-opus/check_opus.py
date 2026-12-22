"""Independent referee check (sympy + mpmath). Filled-beam excerpt. Usage: python check_opus.py"""
import json, pathlib
from sympy import Rational as Q, symbols, Poly, diff, expand, sign, sqrt as ssqrt, simplify, binomial, solve
from mpmath import mp, mpf, quad, sqrt, linspace, nstr, log
mp.dps = 25; x = symbols('x')
E = ['4222975319/3198176548', '1138125153117/2577730297688', '7433983569773/279867860891840',
     '635916643/456882364', '14505955555/28326706568', '44686179629/1133068262720']
S = {'E exact': E, 'P printed Eq.(1.2)': '1.320 .4415 .02656 1.392 .5121 .03944'.split(),
     'A withdrawn 1012.2670v1 Eq.(2)': '2641/2000 .4415 5313/200000 1.392 .5121 .03944'.split(),
     'M': '1.3204 .4415 .02656 1.3919 .5121 .03944'.split(), 'D': '1.3205 .4415 .02656 1.392 .5121 .03944'.split(),
     'S5 five digits': '1.0424 .24590 .0089270 1.1138 .29663 .014362'.split()}
def H(s, p=6):
    s = [Q(c) for c in s]; P = 1+s[0]*x+s[1]*x**2+s[2]*x**3; K = 1+s[3]*x+s[4]*x**2+s[5]*x**3
    N = expand(P*K+p*x*(diff(P, x)*K-P*diff(K, x)))
    return Poly(expand((N+2*(1+x)*diff(N, x))*K-4*(1+x)*N*diff(K, x)), x), K
def f(s): return [mpf(Q(c).p)/Q(c).q for c in s]
def phi(v, X): return (1+X*(v[0]+X*(v[1]+X*v[2])))/(1+X*(v[3]+X*(v[4]+X*v[5])))
def true(m, z, l=0):
    k = (1-m)/m; return quad(lambda u: 2/sqrt(m*(1+k*u**6)), linspace(1/sqrt(1+z), 1/sqrt(1+mpf(l)), 4))
def err(v, m, z, l=0, T=None):
    m = mpf(m); z = mpf(z); l = mpf(l); k = (1-m)/m
    a = 2/sqrt(m)*(phi(v, k/(1+l)**3)/sqrt(1+l)-phi(v, k/(1+z)**3)/sqrt(1+z)); return 100*(a/(T or true(m, z, l))-1)
for n, s in S.items():
    h, K = H(s); c = h.all_coeffs()[::-1]
    print('\n', n, 'H signs', ''.join('0+-'[int(sign(a))] for a in c), 'R increasing on x>0 (Sturm):', h.LC() > 0 and Poly(sum(a*x**i for i, a in enumerate(c[next(i for i, a in enumerate(c) if a):])), x).count_roots(0, None) == 0)
    v = f(s)
    for m in ('.2', '.3', '.4'): print('  Om', m, 'z=.03,.1,1,10,1000:', [nstr(err(v, m, z), 4) for z in ('.03', '.1', 1, 10, 1000)])
    for z2 in (1, 3):
        e = [err(v, '.3', z2, mpf(z2)*i/200) for i in range(200)]; print('  lens grid z2', z2, 'min', nstr(min(e), 6), 'max', nstr(max(e), 6))
    if n[0] in 'MDP':  # section 7 polynomial G1 = QH'-3Q'H and its sign pattern
        G = Poly(expand(K*diff(h.as_expr(), x)-3*diff(K, x)*h.as_expr()), x); print('  G1 deg', G.degree(), 'positive roots', G.count_roots(0, None), 'roots in [0,1]', G.count_roots(0, 1))
pts = json.loads(pathlib.Path(__file__).with_name('fig1-this-paper-curve.json').read_text())
Z = [mpf(10)**(2-mpf(6840-a)/1587) for a, _ in pts]; Y = [mpf(b-768)/13280 for _, b in pts]; T = [true(mpf('.3'), z) for z in Z]
print('\nFig.1 curve (69 vertices from arXiv source fig1.eps), max | |err| - plotted | in percentage points')
for n, s in S.items(): print('  ', n, nstr(max(abs(abs(err(f(s), '.3', z, 0, t))-y) for z, y, t in zip(Z, Y, T)), 4))
# section 7 identity for delta'
a = Q('7/5'); N, K = symbols('N K')
P0, K0 = 1+a*x, 1+Q(3, 2)*x; N0 = P0*K0+6*x*(diff(P0, x)*K0-P0*diff(K0, x)); R = ssqrt(1+x)*N0/K0**2
H0 = (N0+2*(1+x)*diff(N0, x))*K0-4*(1+x)*N0*diff(K0, x)
print('\ndelta identity residual', simplify(diff(R-2*(1+x)*diff(R, x), x)+ssqrt(1+x)*(K0*diff(H0, x)-3*diff(K0, x)*H0)/K0**4))
