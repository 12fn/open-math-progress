"""Independent exact checks (audit). Pure-int arithmetic from the definition.
C_m (per X-string with m minuses, times 2^N) = sum_t s(t) [z^t] (1-z)^m (1+z)^(N-m),
s(t) = (-1)^binom(t,k). Also checks formula (1), the Eq.(29) regrouping, the
comparison |C_2v| <= M P_u P_v / P_n, and X-admissibility classification."""
import sys
from math import comb, cos, sin, pi
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 60

def polymul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i+j] += x*y
    return r

def coeffs(N, k):
    s = [(-1)**(comb(t, k) % 2) for t in range(N+1)]
    out = []
    for m in range(N+1):
        p = [comb(m, i)*(-1)**i for i in range(m+1)]
        q = [comb(N-m, i) for i in range(N-m+1)]
        K = polymul(p, q)
        out.append(sum(s[t]*K[t] for t in range(N+1)))
    return out  # integer A_m, C_m = A_m / 2^N

def admissible(N, k):
    s = [(-1)**(comb(t, k) % 2) for t in range(N+1)]
    plus = all(s[t] == s[N-t] for t in range(N+1))
    minus = all(s[t] == -s[N-t] for t in range(N+1))
    return plus, minus

def P(n):
    r = 1
    for j in range(1, n+1):
        r *= 2*j-1
    return r

def formula(N, r, m):
    D = 2**r; h = D//2; ell = (N-h)//D
    if m % 2: return mp.mpf(0)
    v = m//2; u = N//2 - v
    val = mp.mpf(0.5)*((v == 0) + (u == 0))
    S = mp.mpf(0)
    for j in range(1, h, 2):
        a = mp.pi*j/D
        w = 4/(D*mp.sin(2*a))
        S += (-1)**((j-1)//2)*w*mp.cos(a)**(2*u)*mp.sin(a)**(2*v)
    return val + (-1)**(ell+v)*S

def delta_lam(N, r):
    D = 2**r; h = D//2
    b = {j: mp.cos(mp.pi*j/D)**N/(D/4*mp.sin(2*mp.pi*j/D)) for j in range(1, h, 2)}
    Delta = sum((-1)**((j-1)//2)*b[j] for j in b)
    lam29 = mp.mpf(2)/D*sum(mp.sign(mp.cos(mp.pi*j/D))*mp.cos(mp.pi/4-mp.pi*j/D)**N
                             / abs(mp.cos(2*mp.pi*j/D)) for j in range(1, D, 2))
    return Delta, lam29

if __name__ == "__main__":
    # admissibility classification for k=9
    for k, D in [(9, 16), (17, 32)]:
        pl = [N for N in range(k, 600) if admissible(N, k)[0]]
        mi = [N for N in range(k, 600) if admissible(N, k)[1]]
        print(f"k={k}: +X lengths<600 all ==D*l+D/2? {pl == list(range(D+D//2, 600, D))}; first {pl[:4]}; -X lengths {mi[:6]}")
    worst = 0
    for r, Ns in [(4, [24, 40, 56, 72, 88, 104, 200, 296, 504]), (5, [48, 80, 112]), (6, [96, 160])]:
        k = 2**(r-1)+1
        for N in Ns:
            A = coeffs(N, k)
            two = mp.mpf(2)**N
            # formula (1)
            err = max(abs(A[m]/two - formula(N, r, m)) for m in range(N+1))
            Delta, lam = delta_lam(N, r)
            M = max(abs(A[0]), abs(A[N]))
            n = N//2
            ok = all(abs(A[2*v])*P(n) <= M*P(n-v)*P(v) for v in range(n+1))
            # exact rational check M/2^N vs 1/2+Delta
            print(f"r={r} N={N} formula_err={mp.nstr(err,3)} A0={A[0]} AN={A[N]} "
                  f"M/2^N={mp.nstr(M/two,15)} 1/2+Delta={mp.nstr(0.5+Delta,15)} "
                  f"lam29={mp.nstr(lam,12)} Delta<lam:{Delta<lam} cmp_ok={ok} "
                  f"EG={mp.nstr(1-(M/two)**2,15)} bound={mp.nstr(0.75-lam-lam**2,15)}")
