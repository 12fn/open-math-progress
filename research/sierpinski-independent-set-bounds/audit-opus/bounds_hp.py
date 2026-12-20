"""High-precision check of CCY (7.1): L_m <= z <= U_m, d given, m=1..6.
Fixed-point (2^-P) recursion from gasket_rec.graph_sum (validated against brute force in brute.py).
Independent enclosure of z NOT using CCY's bounds: z in [a_n, a_n + ln2/N^n], a_n = 2 ln f_n / N^(n+1),
which follows from 1 <= G(w/f)(empty) <= 2^C (w(S) <= w(empty) by deleting occupied corners)
and f_n <= M_n <= 2^N f_n.
usage: python3 bounds_hp.py d nmax"""
import sys, mpmath as mp
from gasket_rec import graph_sum
d = int(sys.argv[1]); nmax = int(sys.argv[2]); N = d + 1
P = 1600; mp.mp.dps = 480
S = 1 << P
w0 = [1, 1] + [0] * (N - 1)
w1 = [graph_sum(N, k, w0) for k in range(N + 1)]       # exact integers at stage 1
lnf = mp.log(w1[0]); r = [(x * S) // w1[0] for x in w1]
toR = lambda x: mp.mpf(x) / S
rows = []
for n in range(1, nmax + 1):
    alpha = toR(r[1]); zeta = toR(r[N]) / toR(r[N - 1])
    a = 2 * lnf / mp.mpf(N) ** (n + 1)
    L = a + mp.log(1 + alpha ** 2) / mp.mpf(N) ** n
    U = a + mp.log(1 + zeta ** 2) / mp.mpf(N) ** n
    mono = all(r[k + 1] <= r[k] for k in range(N)) and r[0] == S
    rows.append(dict(n=n, L=L, U=U, a=a, ub=a + mp.log(2) / mp.mpf(N) ** n, mono=mono))
    if n == nmax:
        break
    nw = [graph_sum(N, k, r, P) for k in range(N + 1)]
    lnf = N * lnf + mp.log(toR(nw[0])); r = [(x * S) // nw[0] for x in nw]
last = rows[-1]
zlo = max(x['a'] for x in rows); zhi = min(x['ub'] for x in rows)   # independent enclosure
zL, zU = last['L'], last['U']
print(f"d={d} N={N} stages={nmax} independent z-enclosure width={mp.nstr(zhi - zlo, 3)}  [L_M,U_M] width={mp.nstr(zU - zL, 3)}")
print(f"  z ~ {mp.nstr((zL + zU) / 2, 40)}")
allok = True
for x in rows[:6]:
    m = x['n']; L, U = x['L'], x['U']
    chain = L <= zL and zU <= U
    width_ok = U - L <= mp.log(2) / mp.mpf(N) ** m
    lower_indep = L <= zlo
    upper_indep = U >= zhi
    consistent = L <= zhi and U >= zlo
    ok = chain and width_ok and consistent and x['mono']
    allok &= ok
    print(f"  m={m} z-L~{mp.nstr(zL - L, 4)} U-z~{mp.nstr(U - zU, 4)} width={mp.nstr(U - L, 4)} "
          f"nested={chain} width<=ln2/N^m={width_ok} indepLower={'decisive' if lower_indep else 'unresolved'} "
          f"indepUpper={'decisive' if upper_indep else 'unresolved'} consistent={consistent}")
floor = mp.mpf(10) ** (-(mp.mp.dps - 40))
res = [x for x in rows if x['U'] - x['L'] > floor]  # stages resolvable at this precision
nest = all(res[i]['L'] <= res[i + 1]['L'] and res[i + 1]['U'] <= res[i]['U'] for i in range(len(res) - 1))
print(f"  L nondecreasing & U nonincreasing for resolvable n=1..{len(res)}: {nest}; r_k monotone all stages: {all(x['mono'] for x in rows)}")
print(f"  RESULT d={d}: {'PASS' if allok and nest else 'FAIL'}")
