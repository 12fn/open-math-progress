"""A second, independent computation (floating point, no proof). Needs mpmath. Usage: python3 second.py (about two minutes)
It does not use zeros or power series. It uses h(s) = integral of e^(-ps) b(p) dp over p > 0 (PROOF.md, Section 8)
and gets the differences from b alone:
  m-th difference at the first term = integral of e^(-p s0) (1 + e^(-pi p)) (1 - e^(-pi p))^m b(p) dp,  s0 = 0 for |B_1|, s0 = pi/2 for |A_1|."""
from mpmath import mp, mpf, mpc, e1, exp, log, pi, quad, nstr, cos, sin, findroot
mp.dps = 20
def q_r(x):                                          # q = f - i g, r = f + i g, continued to the left of the imaginary axis (Im x > 0)
    E = e1(1j * x) - (2j * pi if x.real < 0 else 0)
    return -1j * exp(-1j * x) * e1(-1j * x), 1j * exp(1j * x) * E
def parts(x):
    q, r = q_r(x); ph = log(r / q) / 2j; f = (q + r) / 2
    return x - ph, ph, 1 - f / (x * q * r)           # s, phi, phi'
def b(p):                                            # inverse Laplace integral, once by parts; path: up to 0.3 + 10 i, then to the upper left
    def G(x, dx): s, ph, d = parts(x); return (exp(p * s) * cos(ph) * d * dx).imag
    v = quad(lambda t: G(mpc(0.3, t), mpc(0, 1)), [0, .2, .5, 1, 2, 4, 6, 8, 10])
    w = quad(lambda t: G(mpc(0.3 - t, 10 + t), mpc(-1, 1)), [0, 1 / p, 3 / p, 8 / p, 20 / p, 45 / p])
    return -(v + w) / (pi * p)
if __name__ == '__main__':
    lo, hi, n = mpf('0.02'), mpf(9), 450; H = (hi - lo) / n
    P = [lo + H * i for i in range(n + 1)]; b0 = [b(p) for p in P]
    for p, v in list(zip(P, b0))[::25]: print(f'b({nstr(p, 5)}) e^(p pi/2) = {nstr(v * exp(p * pi / 2), 8)}')
    ch = [nstr(P[i] - H * b0[i] / (b0[i + 1] - b0[i]), 6) for i in range(n) if b0[i] * b0[i + 1] < 0]; print('sign changes of b at p =', ch)
    def diff(s0, m):                                 # Simpson; the piece below 0.02 is below 0.13^m * 0.05
        y = [exp(-p * s0) * (1 + exp(-pi * p)) * (1 - exp(-pi * p)) ** m * v for p, v in zip(P, b0)]
        return H / 3 * (y[0] + y[-1] + 4 * sum(y[1:-1:2]) + 2 * sum(y[2:-1:2]))
    for name, s0, ms in (('|B_k| from k = 1', 0, (10, 50, 100, 182, 183, 184)), ('|A_k| from k = 1', pi / 2, (10, 50, 100, 393, 394, 395))):
        for m in ms: print(name, 'order', m, nstr(diff(s0, m), 8))
