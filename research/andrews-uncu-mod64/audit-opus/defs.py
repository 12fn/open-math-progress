"""Audit step 1: definitions of EO_u.

S(n): coefficient of q^n in f4^2/f2^2 (eq. (1.3) of BDSS; Andrews 2018 says Uncu's gf is (q^2;q^4)^-2).
       Computed directly as 1/prod_{s>=1}(1-q^{4s-2})^2 -- a *different* product from the
       prover's prod(1+x^s)^2, so agreement is a real check of the identification.
P(t): [x^t] prod_{s>=1}(1+x^s)^2 (the prover's A(t)).
L(n): literal prose definition: partitions of n, every even part < every odd part,
       no repeated even parts. Brute-force enumeration of all partitions.
EO(n): Andrews' EO(n) (no distinctness), brute force, sanity: gf 1/((1-q)(q^2;q^2)).
"""
import sys

N = 60  # brute force range for literal definitions


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def is_eo(p):
    ev = [x for x in p if x % 2 == 0]
    od = [x for x in p if x % 2 == 1]
    return not ev or not od or max(ev) < min(od)


def L(n):
    c = 0
    for p in partitions(n):
        ev = [x for x in p if x % 2 == 0]
        if is_eo(p) and len(ev) == len(set(ev)):
            c += 1
    return c


def EO(n):
    return sum(1 for p in partitions(n) if is_eo(p))


def series_S(M):
    # 1/prod (1-q^{4s-2})^2 via two passes of the "unbounded multiplicity" DP
    s = [1] + [0] * M
    for part in range(2, M + 1, 4):
        for _ in range(2):
            for i in range(part, M + 1):
                s[i] += s[i - part]
    return s


def series_P(M):
    a = [1] + [0] * M
    for part in range(1, M + 1):
        for _ in range(2):
            for i in range(M, part - 1, -1):
                a[i] += a[i - part]
    return a


if __name__ == '__main__':
    M = 4000
    S = series_S(2 * M)
    P = series_P(M)
    bad = [t for t in range(M + 1) if S[2 * t] != P[t]]
    odd_nonzero = [n for n in range(1, 2 * M, 2) if S[n] != 0]
    print(f'S(2t)==P(t) for 0<=t<={M}: {"OK" if not bad else bad[:5]}')
    print(f'S(odd)==0 for odd n<{2*M}: {"OK" if not odd_nonzero else odd_nonzero[:5]}')
    # EO sanity vs Andrews' 1/((1-q)(q^2;q^2))
    eo_gf = [0] * (N + 1)
    base = [1] + [0] * N
    for part in range(2, N + 1, 2):
        for i in range(part, N + 1):
            base[i] += base[i - part]
    acc = 0
    for i in range(N + 1):
        acc += base[i]
        eo_gf[i] = acc
    eo_ok = all(EO(n) == eo_gf[n] for n in range(0, 31))
    print(f'brute EO(n) == 1/((1-q)(q^2;q^2)) for n<=30: {eo_ok}; EO(8)={EO(8)} (Andrews: 12)')
    print('n  S(n)=series  L(n)=literal-prose')
    first_diff = None
    for n in range(0, 46):
        l = L(n)
        if first_diff is None and l != S[n]:
            first_diff = n
        if n <= 24 or n in (42,):
            print(n, S[n], l)
    print('first n with S(n)!=L(n):', first_diff)
    print('first even n with S(n)!=L(n):',
          next(n for n in range(0, 46, 2) if S[n] != L(n)))
    # Paper's own *proved* results, tested against both readings
    print("Paper Thm 5.2: EO_u(98n+r)=0 mod 64, r in {22,36,64,50,78,92}")
    for r in (22, 36):
        print('  r', r, 'series', S[r] % 64, 'literal', L(r) % 64)
    print("Paper (1.5) / Thm 3.1: EO_u(10n+r)=0 mod 2, r in {2,6}")
    print('  series', [S[10 * n + r] % 2 for n in range(4) for r in (2, 6)])
    print('  literal', [L(10 * n + r) % 2 for n in range(4) for r in (2, 6)])
    print("Paper (5.x) p=7 k=0 mod 16 / Cor 3.1 p=5 EO_u(50n+10r+4)=0 mod 16:")
    print('  series', [S[50 * n + 10 * r + 4] % 16 for n in range(2) for r in (1, 2, 3, 4)])
    print('  literal', [L(10 * r + 4) % 16 for r in (1, 2, 3, 4)])
