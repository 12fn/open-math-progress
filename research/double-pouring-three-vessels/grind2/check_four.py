"""Section 9. Verify the size-4 witnesses and all exceptional affine cases.

Run with the path to a compiled check_chains.cpp and the affine certificate.
Only the C++ verifier is used for the Section 6 families. No search or SAT
solver output is imported.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path
import subprocess
import sys

U_MIN = 1 << 30
C = F(3, 20)
TOP = F(28, 5)
# q = n/16 modulo 20 and the four choices of h for M = 0,1,2,3 mod 4.
CHOICES = {1: [23]*4, 3: [9]*4, 7: [1]*4, 9: [7, 7, 27, 7],
           11: [13]*4, 13: [-1]*4, 17: [11, 11, -9, 11], 19: [-3]*4}
# Each row is (A, B, mu), n = (A/16)*U+B, M = mu mod 4.
CASES = [(80, 16, 3), (80, 48, 2), (89, -48, 3), (87, 112, 3),
         (85, -48, 3), (83, 112, 3), (80, 16, 1)]


def need(test, message):
    if not test:
        raise ValueError(message)


def valuation(n):
    return (n & -n).bit_length() - 1 if n else 1000  # only used with a cap


def lines(k):
    """rho, m, 2*m', D. T=2^k. The allowed offsets include both endpoints."""
    t = 1 << k
    f = 3*t // 20
    for rho in (-1, 0, 1):
        for m in range(max(0, f-3), min(t, f+3)):
            m2 = 2*m+1+rho
            d = C*t-F(m2, 2)
            if abs(d) <= 2:
                yield rho, m, m2, d


def low(q, h):
    """Return an upper bound on n-5U for a direct equality with 2<=k<12."""
    maximum = 0
    b = (12*q+h)//5
    for k in range(2, 12):
        t = 1 << k
        for rho, m, m2, d in lines(k):
            w = t*b//4-2*m2*q
            bits = min(k, 3+valuation(m2))
            s = valuation(w)
            length = s+1 if s < bits else 0
            # Each pair gives the two possible values of T*d_i.
            values = [tuple(((m >> (k-r))+eps) << (k-r) for eps in (0, 1))
                      for r in range(k+1)]
            for H in (1, 2, 4, 8):
                z = d*H/4
                target = C+5*z+(rho-d)/t
                if min(target, target+3*z/5) > F(1001, 1000):
                    continue
                if max(target, target+3*z/5) < F(-1, 1000):
                    continue
                for ranks in combinations_with_replacement(range(k+1), length):
                    last = ranks[-1] if length else 0
                    if length and last < k-s:
                        continue
                    if z > 0:
                        bound = max(pair[1] for pair in values[last:])
                    else:
                        bound = min(pair[0] for pair in values[last:])
                    for choices in product(*(values[r] for r in ranks)):
                        total = sum(x << i for i, x in enumerate(choices))
                        if (w-total) % (1 << length):
                            continue
                        # Delta <= slope * U + intercept.
                        slope = (F(bound, t)-target)/z
                        intercept = (-h*F(t, 20)+total-bound*2**length)*H/z
                        need(slope <= 0, 'unbounded low phase')
                        maximum = max(maximum, slope*U_MIN+intercept)
    return maximum


def high(q, h, mu, j, ell):
    """Enclose every possible equality with j<12 and k>=16.

    A yielded (base, error, constant) means |n-base*U-constant| <= error*U.
    """
    H = 1 << ell
    J = 1 << j
    k = 16+(mu-j-ell) % 4
    t = 1 << k
    theta0 = F(-h, 20)
    for rho, m, m2, d in lines(k):
        z = d*H/4
        lo, hi = sorted((C+5*z, C+TOP*z))
        lo -= F(1, 16384)
        hi += F(1, 16384)
        if lo > (theta0+J-1)/J or hi < theta0/J:
            continue
        w = -2*m2*q+F(m2+2*rho, 2)*J
        if w.denominator != 1:
            continue
        w = int(w)
        bits = 3+valuation(m2)
        need(bits <= 7, 'unexpected number of bits')
        if w % (1 << bits):
            s = valuation(w)
            if abs(z)*5 > F(2**s+1, J)+F(1, 128):
                continue

        def visit(i, previous, total, residue, error, offset):
            # J*theta = total + offset/T up to error, plus terms still to add.
            # Early ranks are 0..7, rank 8 stands for the intermediate range.
            remaining = J-(1 << i)
            if (total+error+remaining)/J < lo-F(1, 64):
                return
            if (total-error)/J > hi+F(1, 64):
                return
            if residue % (1 << min(i, bits)):
                return
            if i == j:
                if residue % (1 << bits):
                    return
                base = (total/J-C)/z
                radius = error/J/abs(z)
                constant = (offset/J-rho+d)*J*4/d
                if base+radius <= 5 and (base+radius-5)*U_MIN+constant < 16:
                    return
                if base-radius >= TOP and (base-radius-TOP)*U_MIN+constant >= 0:
                    return
                if not radius and (base*U_MIN) % 64 == 0:
                    if (constant-16*q) % 64:
                        return
                    if (base*(1 << (30+(mu-30) % 4))+constant-16*q) % 5:
                        return
                yield base, radius, constant
                return
            for r in range(previous, 8):
                for eps in (0, 1):
                    value = F((m >> (k-r))+eps, 2**r)
                    yield from visit(i+1, r, total+value*2**i, residue, error, offset)
            if previous <= 8:
                yield from visit(i+1, 8, total+C*2**i, residue,
                                 error+F(2**i, 128), offset)
            for r in range(max(k-bits+1, previous), k+1):
                for eps in (0, 1):
                    v = ((m >> (k-r))+eps) << (k-r)
                    yield from visit(i+1, r, total+C*2**i, residue-v*2**i,
                                     error, offset+(v-t*C)*2**i)
        yield from visit(0, 0, theta0, w, F(0), F(0))


def verify_direct():
    need(set(CHOICES) == {q for q in range(20) if gcd(q, 20) == 1}, 'residue list')
    covered = set(CASES)
    covered.update([(80, 16, 0), (80, 16, 2), (88, 16, 0),
                    (88, 16, 2), (84, 16, 1)])
    for q, choices in CHOICES.items():
        need(len(choices) == 4, 'missing phase')
        bounds = {}
        for mu, h in enumerate(choices):
            need(-9 <= h <= 27 and (h-3*q) % 20 == 0, 'invalid h')
            if h not in bounds:
                bounds[h] = low(q, h)
            need(bounds[h] < 320, 'large low-phase exception')
            if 16*q <= bounds[h]:
                need((80, 16*q, mu) in covered, 'uncovered low phase')
            for j in range(12):
                for ell in range(4):
                    for a, radius, b in high(q, h, mu, j, ell):
                        need(radius == 0 and (a*16, b, mu) in covered,
                             f'uncovered high phase {(q, h, mu, a, radius, b)}')


def incompatible(clauses, x=0, modulus=1, limit=None):
    """Exclude t=x mod modulus, optionally just in the range 0 <= t < limit."""
    # Invariant: 0 <= x < modulus. The least lift can only increase.
    if limit is not None and x >= limit:
        return True
    pending = []
    for clause in clauses:
        options = []
        for p, r in clause:
            g = gcd(p, modulus)
            if (x-r) % g:
                continue
            if p == g:
                break  # already satisfied
            if limit is not None and modulus*(p//g) >= limit:
                step = ((r-x)//g * pow(modulus//g, -1, p//g)) % (p//g)
                if x+step*modulus >= limit:
                    continue
            options.append((p, r))
        else:
            if not options:
                return True
            pending.append(options)
    if not pending:
        return False
    branch = min(pending, key=len)
    pending.remove(branch)
    for p, r in branch:
        g = gcd(p, modulus)
        factor = p//g
        multiple = ((r-x)//g * pow(modulus//g, -1, factor)) % factor
        if not incompatible(pending, x+multiple*modulus, modulus*factor, limit):
            return False
    return True


def verify_affine(exe, file):
    rows = [tuple(map(int, line.split())) for line in Path(file).read_text().splitlines()]
    commands = []
    for case, a, p, d in rows:
        need(0 <= case < len(CASES), 'invalid case')
        A, B, mu = CASES[case]
        if p:
            lower = A*625-(B < 0)
            commands.append(f'{lower} {lower+1} {a} {p} {d}\n')
        else:
            need(3 <= a <= 255 and a % 2 and d == 0, 'invalid factor')
    output = subprocess.check_output([exe, '--affine'], input=''.join(commands), text=True)
    need(len(output.splitlines()) == len(commands), 'missing family result')
    results = iter(output.splitlines())
    clauses = [[] for _ in CASES]
    for case, a, p, d in rows:
        A, B, mu = CASES[case]
        if not p:
            exclusions = [(a, 0)]
        else:
            r = list(map(int, next(results).split()))
            need(len(r) == 2*r[0]+1, 'malformed exclusion list')
            exclusions = zip(r[1::2], r[2::2])
        clause = set()
        for h, b in exclusions:
            if p and gcd(h, b) != 1:
                continue
            # M=mu+4t. Test 2^mu*(A-16b)*16^t + 16B mod h.
            x = (A-16*b)*(1 << mu) % h
            values = [x]
            while x*16 % h != values[0]:
                x = x*16 % h
                values.append(x)
            for i, v in enumerate(values):
                if ((v+16*B) % h == 0) == bool(p):
                    clause.add((len(values), i))
        clauses[case].append(sorted(clause))
    for i, group in enumerate(clauses):
        need(incompatible(group), f'uncovered affine case {i}')


if __name__ == '__main__':
    try:
        verify_affine(sys.argv[1], sys.argv[2])
        verify_direct()
    except (ValueError, IndexError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f'Rejected valuation-four certificate: {error}')
    print('Verified size-4 witnesses and all seven exceptional families')
