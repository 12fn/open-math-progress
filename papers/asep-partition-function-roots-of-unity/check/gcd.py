"""The greatest common divisor of all weights for alpha = beta, gamma = delta, exactly in Z[alpha, gamma, q]. Needs sympy."""
from sympy import ZZ, ring
from tableaux import polynomial, words

R, al, ga, q = ring("alpha gamma q", ZZ)
for r in range(4):
    for n in range(1, 6 - r):
        g, k = R(0), 0
        for w in words(n, r):
            p = {}
            for (i, j, m, l, e), c in polynomial(w):
                p[i + j, m + l, e] = p.get((i + j, m + l, e), 0) + c
            g, k = g.gcd(R.from_dict(p)), k + 1
        want = R(1)
        for i in range(r, r + (n + 1) // 2):
            want *= al + q**i * ga
        assert g in (want, -want), (n, r, g)
        print("r = %d, n = %d: gcd of %d weights = product of alpha + q^k gamma, k = %d..%d" % (r, n, k, r, r + (n + 1) // 2 - 1))
