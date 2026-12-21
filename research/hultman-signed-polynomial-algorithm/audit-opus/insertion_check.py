"""Check §6: with independent marks P_j, H_m from (8) satisfies m H_{m+1} = L H_m, H_1 = P_1."""
import sympy as sp
from math import factorial
from hult import moments
x, y, z = sp.symbols('x y z'); M = 8
P = sp.symbols('P1:%d' % (M + 2))
s = sp.Symbol('s')
def Hn(n):
    S = sum(P[j-1] * (x**j + y**j - 2*z**j) / (2*j) * s**j for j in range(1, n + 1))
    K = sp.series(sp.exp(S), s, 0, n + 1).removeO()
    Kn = sp.Poly(sp.expand(K.coeff(s, n)), x, y, z)
    W = moments(n)
    return sp.expand(sum(c * W[m] for m, c in zip(Kn.monoms(), Kn.coeffs())) / factorial(n - 1))
def L(f, m):
    out = 0
    for a in range(1, m + 1):
        out += (a * sum(P[i-1] * P[a-i] for i in range(1, a + 1)) + a*a * P[a]) * sp.diff(f, P[a-1])
    for a in range(1, m + 1):
        for b in range(1, m + 1):
            if a + b + 1 <= M + 1:
                out += 2 * a * b * P[a + b] * sp.diff(f, P[a-1], P[b-1])
    return sp.expand(out)
H = {m: Hn(m) for m in range(1, 7)}
print('H1 == P1:', H[1] == P[0])
for m in range(1, 6):
    print(m, sp.expand(m * H[m + 1] - L(H[m], m)) == 0)
print('H4 =', H[4])
