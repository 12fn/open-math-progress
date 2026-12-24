"""Numbers for README.md and PROOF.md. Python 3.9, standard library only, one process, a few seconds.
All fractional parts of n/k! are computed exactly with integers. Only the last step (cosines, products) is in floating point.
These are tests and examples, not proofs."""
import cmath
import math
import random
from fractions import Fraction as F
from itertools import product

TOP = 1300
FAC = [1]
for k in range(1, TOP + 60):
    FAC.append(FAC[-1] * k)
errors = 0


def check(name, ok):
    global errors
    errors += not ok
    print(('ok      ' if ok else 'WRONG   ') + name)


def e(t):
    return cmath.exp(2j * math.pi * t)


def parts(n):
    """the pairs (k, fractional part of n/k!), k = 2, 3, ..., until n/k! < 10^-18"""
    k = 2
    while k < len(FAC) and n * 10**18 > FAC[k]:
        r = n % FAC[k]
        yield k, (float(F(r, FAC[k])) if r else 0.0)
        k += 1


def f(n):
    """prod cos(pi n/k!). The parity of the integer part of n/k! gives the sign."""
    p, k = 1.0, 2
    while k < len(FAC) and n * 10**18 > FAC[k]:
        p *= math.cos(math.pi * float(F(n % (2 * FAC[k]), FAC[k])))
        k += 1
    return p


def phi(n, law):
    """mean of e(nX) for X = sum of digits/k!; law(k) = list of probabilities of the digits 0, 1, ..."""
    z = 1
    for k, r in parts(n):
        z *= sum(p * e(r * i) for i, p in enumerate(law(k)))
    return z


def dist(t):
    t %= 1
    return min(t, 1 - t)


def coin(k):
    return (.5, .5)


print('1. The function f(n) = cos(pi n/2!) cos(pi n/3!) cos(pi n/4!) ...')
for k in range(2, 13):
    print(f'   f({k}!) = {f(FAC[k]):+.4f}', end='\n' if k % 3 == 1 else '')
print()
check('f(k!) has the sign of (-1)^(k+1) for k = 2, ..., 60', all(f(FAC[k]) * (-1)**(k + 1) > 0 for k in range(2, 61)))
Y = [sum(F(s, 2 * FAC[k]) for k, s in zip(range(2, 8), c)) for c in product((1, -1), repeat=6)]
check('mean of e(nY) over all 64 results of six coins = product of the six cosines, n < 40',
      all(abs(sum(e(n * y) for y in Y) / 64 - math.prod(math.cos(math.pi * n / FAC[k]) for k in range(2, 8))) < 1e-9
          for n in range(1, 40)))
S1 = math.e - 2
check('coins 0 and 1: phi(n) = exp(pi i (e-2) n) f(n) for n < 3000',
      all(abs(phi(n, coin) - e(n * S1 / 2) * f(n)) < 1e-9 for n in range(1, 3000)))

print('\n2. Attempts to remove the sign. z0 = e(-w), w = sum of b_k/k!. In the coin form the mean is phi(n) = E e(nX).')
print('   Each attempt fails at n = sum of c_k (k-1)!, with c_k/k close to 1/N, for the k in a set S:')
random.seed(5)
B = {'all b_k = 0 (z0 = 1)': [0] * TOP, 'all b_k = 1': [1] * TOP, 'b_k = 0, 1, 0, 1, ...': [k % 2 for k in range(TOP)],
     'b_k random, 0 or 1': [random.randint(0, 1) for _ in range(TOP)],
     'b_k random, -2 to 3': [random.randint(-2, 3) for _ in range(TOP)]}


def turns(n, b):
    """n w mod 1"""
    return sum(b[k] * r for k, r in parts(n) if k < TOP and r) % 1


def witness(b, N, start):
    """step 3 of Section 3 of the proof: take the k with b_k - 1/2 of one sign until the sum is near 1/2"""
    up = [k for k in range(start, TOP) if b[k] >= 1]
    down = [k for k in range(start, TOP) if b[k] <= 0]
    S, total = [], F(0)
    for k in (up if len(up) >= len(down) else down):
        c = round(F(k, N))
        if abs(total) + abs(b[k] - F(1, 2)) * F(c, k) > F(1, 2) + F(1, 4 * N):
            break
        S.append((k, c))
        total += (b[k] - F(1, 2)) * F(c, k)
    return S, float(abs(total))


worst = 0
for name, b in B.items():
    for N in (10, 50, 200):
        S, total = witness(b, N, 600)
        n = sum(c * FAC[k - 1] for k, c in S)
        z = phi(n, coin) * e(-turns(n, b))
        print(f'   {name:24s} N = {N:3d}: {len(S):3d} terms, |phi(n)| = {abs(z):.4f}, z0^n phi(n) = {z.real:+.4f} {z.imag:+.4f}i')
        if N == 200:
            worst = max(worst, abs(z + 1))
check(f'for N = 200 all values z0^n phi(n) are near -1 (largest distance {worst:.3f})', worst < .15)
w = F(math.isqrt(2 * 10**400), 10**200) - 1     # a "typical" z0 fails already at factorials
vals = [(k, abs(phi(FAC[k], coin)), dist(float(w * FAC[k] % 1))) for k in range(20, 100)]
k, a, d = max(vals, key=lambda v: v[2])
print(f'   w = sqrt(2) - 1: at n = {k}!, |phi(n)| = {a:.4f}, but n w is {d:.3f} away from the integers')
check('sqrt(2) - 1 fails at a factorial', a > .99 and d > .4)

print('\n3. The bookkeeping of the proof, with exact fractions')
bad = 0
for _ in range(200):      # formulas (4) and (5) for w = sum of b_k/k!, k <= 40, digits up to 40
    top, m = 40, random.choice((1, 3, 5))
    b = [random.randint(-2, 3) for _ in range(top + 1)]
    E = [F(random.randint(0, 6), 3) for _ in range(top + 1)]
    w = sum(F(b[j], FAC[j]) for j in range(2, top + 1)) / m
    S = {k: random.randint(0, k // 4) for k in random.sample(range(4, 30), 6)}
    n = sum(c * FAC[k - 1] for k, c in S.items())
    R = sum((F(n, FAC[j]) % 1) * E[j] for j in range(2, top + 1))
    u = {k: sum((b[j] - m * E[j]) * F(FAC[k], FAC[j]) for j in range(k, top + 1)) for k in S}
    bad += (m * (n * w - R) - sum(F(c, k) * u[k] for k, c in S.items())).denominator != 1
    for j in range(2, top + 1):
        t = sum(F(c * FAC[k - 1], FAC[j]) for k, c in S.items() if k < j)
        bad += F(n, FAC[j]) % 1 != F(S.get(j, 0), j) + t or t > F(1, 2 * j)
check('formulas (4) and (5) in 200 random cases', bad == 0)

print('\n4. Equally likely digits 0, ..., h-1')
for h in (3, 5):
    law = [1 / h] * h
    q = -min(sum(math.cos(2 * math.pi * i * t / 20000) for i in range(-(h // 2), h // 2 + 1)) / h for t in range(20000))
    big, ok = 0, True
    for n in range(1, 20001):
        z = phi(n, lambda k: law) * e(-n * (h // 2) * S1)
        if abs(z) > q + 1e-6:
            big += 1
            ok &= abs(z - abs(z)) < 1e-7
    check(f'h = {h}: z0^n phi(n) = |phi(n)| for the {big} numbers n <= 20000 with |phi(n)| > {q:.4f}', ok and big > 0)
print('   |phi(n)| at n = 5!, 10!, 20!, 40! for h = 3:',
      ', '.join(f'{abs(phi(FAC[k], lambda j: (1/3, 1/3, 1/3))):.4f}' for k in (5, 10, 20, 40)))

print('\n5. Biased coins with P(1) = 1/10, P(0) = 9/10, and z0 = 1')
for N in (20, 100):
    S = [(k, round(F(k, N))) for k in range(700, 700 + 5 * N)]
    z = phi(sum(c * FAC[k - 1] for k, c in S), lambda k: (.9, .1))
    print(f'   N = {N:3d}: {len(S)} terms, |phi(n)| = {abs(z):.4f}, phi(n) = {z.real:+.4f} {z.imag:+.4f}i')
check('phi(n) is near -|phi(n)| there', abs(z + abs(z)) < .05 and abs(z) > .9)

print('\n6. Another group: fractions with a power of 2 in the denominator, modulo 1')
n_ = [0, 0]
while len(n_) < 60:
    n_.append(n_[-1] + len(n_) + 8)       # gaps 10, 11, 12, ...
for N in (10, 40):
    S = list(range(12, 12 + N))
    g = sum(F(2**(n_[k] - n_[k - 1]) // N, 2**n_[k]) for k in S)
    z = 1
    for j in range(2, 60):
        z *= (1 + e(float(g * 2**n_[j - 1] % 1))) / 2
    print(f'   {N} terms: |phi(g)| = {abs(z):.4f}, phi(g) = {z.real:+.4f} {z.imag:+.4f}i')
check('phi(g) is near -|phi(g)| there', abs(z + abs(z)) < .05)

print('\n7. Planted errors: each of these false statements must be recognised as false')
false = {
    'z0 = 1 works for the coins at the n of part 2': abs(phi(sum(c * FAC[k - 1] for k, c in witness(B['all b_k = 0 (z0 = 1)'], 200, 600)[0]), coin) - 1) < .5,
    'f(k!) is positive for all k': all(f(FAC[k]) > 0 for k in range(2, 20)),
    'for h = 3 the bound 1/3 can be replaced by 0.2': all(
        (lambda z: abs(z) <= .2 or abs(z - abs(z)) < 1e-7)(phi(n, lambda k: (1/3, 1/3, 1/3)) * e(-n * S1)) for n in range(1, 3000)),
}
for name, value in false.items():
    check('recognised as false: ' + name, not value)
print('\nALL CHECKS PASS' if not errors else f'\n{errors} CHECKS FAILED')
raise SystemExit(errors > 0)
