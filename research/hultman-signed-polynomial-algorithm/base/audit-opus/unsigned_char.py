"""Independent exact unsigned computation via symmetric-group characters.
C_1(mu) = #{n-cycles sigma : sigma*gamma^{-1} has type mu}
        = |C_mu| * Int_0^1 prod_i ((1-s)^{mu_i} - (-s)^{mu_i}) ds
(only hook characters are nonzero on an n-cycle; sum_r chi_hook_r(mu) t^r =
prod(1-(-t)^{mu_i})/(1+t); 1/binom(n-1,r) = n*Beta integral).
Distance distributions from exponential formula, evaluated at s=0..N-1 and
integrated exactly by Newton-Cotes weights. No partition enumeration."""
import sys
from fractions import Fraction
from math import factorial

N = int(sys.argv[1]) if len(sys.argv) > 1 else 64
pts = list(range(N))  # exact for degree <= N-1

def poly_mul(p, q):
    r = [Fraction(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i+j] += a*b
    return r

# Newton-Cotes weights w_j = int_0^1 L_j
weights = []
for j in pts:
    L = [Fraction(1)]
    for m in pts:
        if m != j:
            L = poly_mul(L, [Fraction(-m, j-m), Fraction(1, j-m)])
    weights.append(sum(c/(i+1) for i, c in enumerate(L)))

def f(a, s):
    return (1-s)**a - (-s)**a

def run(stat, dims):
    """stat(a)->tuple of exponents; returns per n dict exponent->Fraction count."""
    acc = {n: {} for n in range(1, N+1)}
    for si, s in enumerate(pts):
        H = [None]*(N+1)
        H[0] = {(0,)*len(dims): 1}
        for n in range(1, N+1):
            tot = {}
            for a in range(1, n+1):
                c = factorial(n-1)//factorial(n-a) * f(a, s)
                if c == 0: continue
                e = stat(a)
                for key, val in H[n-a].items():
                    k2 = tuple(x+y for x, y in zip(key, e))
                    tot[k2] = tot.get(k2, 0) + c*val
            H[n] = tot
        w = weights[si]
        for n in range(1, N+1):
            A = acc[n]
            for key, val in H[n].items():
                A[key] = A.get(key, 0) + w*val
    for n in range(1, N+1):
        for x in acc[n].values():
            assert Fraction(x).denominator == 1, "non-integer"
    return acc

if __name__ == "__main__":
    certs = {}
    for name in ["A264614", "A264616"]:
        certs[name] = {int(l.split()[0]): list(map(int, l.split()[1:])) for l in open(f"../certificates/{name}.txt")}
    r3 = run(lambda a: (a//2,), (N//2+1,))
    bad = 0
    for n in range(1, N+1):
        row = [0]*(n//2+1)
        for (d,), v in r3[n].items(): row[d] += int(v)
        assert sum(row) == factorial(n-1)
        if row != certs["A264614"][n]:
            bad += 1; print("A264614 MISMATCH", n, row, certs["A264614"][n])
    print("A264614 rows 1..%d compared, mismatches=%d" % (N, bad), flush=True)
    r4 = run(lambda a: (a//3, 1 if a % 3 == 2 else 0), (N//3+1, N//2+1))
    bad = 0
    for n in range(1, N+1):
        row = [0]*((n+1)//3+1)
        for (v, w), val in r4[n].items():
            if val: row[v + (w+1)//2] += int(val)
        assert sum(row) == factorial(n-1)
        if row != certs["A264616"][n]:
            bad += 1; print("A264616 MISMATCH", n, row, certs["A264616"][n])
    print("A264616 rows 1..%d compared, mismatches=%d" % (N, bad), flush=True)
