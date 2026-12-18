"""Section 4 check: exact power-series arithmetic (integers, no CAS) for the generating functions
E, F, V, U, D, T, T0, Fin, S and comparison of [x^n] S with F_{2n-5} - [n odd] for 3 <= n <= N."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
def mul(a, b):
    c = [0] * (N + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(0, N + 1 - i):
                if b[j]: c[i + j] += ai * b[j]
    return c
def add(a, b): return [x + y for x, y in zip(a, b)]
def sc(k, a): return [k * x for x in a]
def mono(k, c=1):
    a = [0] * (N + 1)
    if k <= N: a[k] = c
    return a
def inv(a):          # 1/a, a[0] = 1
    b = [0] * (N + 1); b[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1))
    return b
one = mono(0); x = mono(1)
# e_m, f_m: Smirnov words of length m over {l,a,b} with prescribed first and last letter (equal / different)
e = [0] * (N + 1); f = [0] * (N + 1); e[1] = 1
for m in range(2, N + 1): e[m] = 2 * f[m - 1]; f[m] = e[m - 1] + f[m - 1]
V = sc(2, add(e, f))                                   # cores v'
U = add(mono(2), mul(mono(3), V))                      # u l1 | u v' b l1
D = mul(mono(3), add(one, add(e, sc(3, f))))           # d v'' b l1
# T: sequences of l, b, D-blocks without 'l l', 'b b':  T = (1+x)/(1 - x - (1+x) D)
T = mul(add(one, x), inv(add(add(one, sc(-1, x)), sc(-1, mul(add(one, x), D)))))
T0 = mul(T, inv(add(one, x)))                          # first letter not b
Fin = add(add(mul(x, U), mono(2)), mul(mono(3), V))
S = mul(x, mul(mul(T0, Fin), inv(add(one, sc(-1, mul(U, T))))))
corr = [0] * (N + 1)
for n in range(3, N + 1, 2): corr[n] = 1               # x^3 + x^5/(1-x^2)
S = add(S, sc(-1, corr))
fib = [0, 1]
while len(fib) < 2 * N: fib.append(fib[-1] + fib[-2])
ok = all(S[n] == fib[2 * n - 5] - n % 2 for n in range(3, N + 1)) and S[:3] == [0, 0, 0]
print("coefficients n=3..16:", S[3:17])
print("[x^n]S = F_{2n-5} - [n odd] for 3 <= n <=", N, ":", "OK" if ok else "FAIL")
