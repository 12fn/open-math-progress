"""Section 11. Verify the size-8 witnesses and the 18 exceptional formulas.

Run with the path to a compiled check_chains.cpp and five.txt.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys

from check_four import incompatible, need, valuation

U_MIN = 1 << 35
C = F(3, 40)
TOP = F(28, 5)
# For Q=q mod 40 and mu=M mod 4, try every h in the indicated tuple.
CHOICES = {
    1: [(23, 43), (63,), (3, 23), (-17,)],
    3: [(9,), (-11,), (9,), (29,)],
    7: [(41,), (21,), (1, 21), (21,)],
    9: [(7, 47), (27,), (-13, 7), (47,)],
    11: [(13,), (-7, 13), (33,), (13,)],
    13: [(39,), (19,), (19,), (19,)],
    17: [(11,), (-9, 11), (51,), (31,)],
    19: [(-3,), (17,), (-3,), (17,)],
    21: [(43,), (23,), (3,), (3,)],
    23: [(9,), (-11,), (-11, 9), (9,)],
    27: [(41,), (-19,), (1,), (1,)],
    29: [(7,), (27,), (7,), (-13,)],
    31: [(-7,), (-7,), (-7,), (13,)],
    33: [(-1,), (19,), (-1, 19), (-21,)],
    37: [(-9,), (-9,), (-9,), (11,)],
    39: [(-3,), (17,), (-3, 17), (17,)],
}
# (A, B, mu) gives n = A*U/64+B.
CASES = [
    (320, 32, 0),
    (320, 32, 1),
    (320, 32, 2),
    (320, 32, 3),
    (320, 96, 0),
    (320, 96, 1),
    (320, 96, 2),
    (320, 96, 3),
    (320, 288, 2),
    (332, 224, 0),
    (336, 32, 2),
    (340, -96, 0),
    (341, 288, 2),
    (348, 224, 0),
    (352, 32, 1),
    (352, 32, 2),
    (352, 416, 1),
    (356, -96, 0),
]


def lines(k):
    """rho, m, 2*m', D. T=2^k. The allowed offsets include both endpoints."""
    t = 1 << k
    f = 3*t // 40
    for rho in (-1, 0, 1):
        for m in range(max(0, f-5), min(t, f+5)):
            m2 = 2*m+1+rho
            d = C*t-F(m2, 2)
            if abs(d) <= 4:
                yield rho, m, m2, d
                if rho:
                    yield F(rho, 2), m, m2, d


@cache
def low(q, h):
    """Return an upper bound on n-5U for a candidate with 3<=k<15."""
    maximum = 0
    b = (12*q+h)//5
    for k in range(3, 15):
        t = 1 << k
        for rho, m, m2, d in lines(k):
            w = t*b//8-2*m2*q
            bits = min(k, 4+valuation(m2))
            # Each pair gives the two possible values of T*d_i.
            values = [tuple(((m >> (k-r))+eps) << (k-r) for eps in (0, 1))
                      for r in range(k+1)]
            for H in ((4,) if abs(rho)==F(1,2) else (1, 2, 4, 8, 16)):
                z = d*H/8
                target = C+5*z+(rho-d)/t
                if min(target, target+3*z/5) > F(1001, 1000):
                    continue
                if max(target, target+3*z/5) < F(-1, 1000):
                    continue
                # Keep the extreme partial sum for each rank and residue.
                states = {(0, w % (1 << bits)): 0}
                for i in range(bits):
                    nxt = {}
                    for (rmin, residue), total in states.items():
                        for r in range(rmin, k+1):
                            for x in values[r]:
                                if (residue-x) % 2:
                                    continue
                                key = (r, ((residue-x)//2) % (1 << (bits-i-1)))
                                val = total+(x << i)
                                if key not in nxt or (nxt[key]-val)*d < 0:
                                    nxt[key] = val
                    states = nxt
                for (last, residue), total in states.items():
                    bound = (max(pair[1] for pair in values[last:]) if z > 0
                             else min(pair[0] for pair in values[last:]))
                    slope = (F(bound, t)-target)/z
                    intercept = (-h*F(t, 40)+total-bound*2**bits)*H/z
                    need(slope <= 0, 'unbounded low phase')
                    maximum = max(maximum, slope*U_MIN+intercept)
    return maximum


def high(q, h, mu, j, ell):
    """Enclose every possible equality with j<15 and k>=17.

    A yielded (base, error, constant) means |n-base*U-constant| <= error*U.
    """
    H = 1 << ell
    J = 1 << j
    k = 20+(mu-j-ell) % 4
    t = 1 << k
    theta0 = F(-h, 40)
    for rho, m, m2, d in lines(k):
        if abs(rho) == F(1, 2) and ell != 2:
            continue
        z = d*H/8
        lo, hi = sorted((C+5*z, C+TOP*z))
        lo -= F(1, 16384)
        hi += F(1, 16384)
        if lo > (theta0+J-1)/J or hi < theta0/J:
            continue
        w = -2*m2*q+F(m2+2*rho, 2)*J
        if w.denominator != 1:
            continue
        w = int(w)
        bits = 4+valuation(m2)
        need(bits <= 9, 'unexpected number of bits')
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
                constant = (offset/J-rho+d)*J*8/d
                if base+radius <= 5 and (base+radius-5)*U_MIN+constant < 32:
                    return
                if base-radius >= TOP and (base-radius-TOP)*U_MIN+constant >= 0:
                    return
                if not radius and (base*U_MIN) % 256 == 0:
                    if (constant-32*q) % 256:
                        return
                    if (base*(1 << (35+(mu-35) % 4))+constant-32*q) % 5:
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


def common_formulas(lists, scale=64, minimum=U_MIN):
    """Compare all choices before discarding any (A, B, mu) for this phase."""
    for left, right in combinations(lists, 2):
        for A, B, _ in left:
            for a, b, _ in right:
                if A != a:
                    need(abs(A-a)*minimum > scale*abs(B-b), 'unseparated affine formulas')
    return set.intersection(*lists)


def verify_phases():
    need(set(CHOICES) == {q for q in range(40) if gcd(q, 40) == 1}, 'residue list')
    for q, phases in CHOICES.items():
        need(len(phases) == 4, 'missing phase')
        for mu, choices in enumerate(phases):
            need(choices, 'missing choice')
            lists = []
            for h in choices:
                need(-21 <= h <= 63 and (12*q+h) % 5 == 0, 'invalid h')
                b = (12*q+h)//5
                need(b % 2 and (b-q) % 8, 'invalid b')
                maximum = low(q, h)
                failures = {(320, d, mu) for d in range(32*q, int(maximum)+1, 1280)}
                for j in range(15):
                    for ell in range(5):
                        for a, radius, b in high(q, h, mu, j, ell):
                            need(radius == 0, 'positive radius')
                            failures.add((a*64, b, mu))
                lists.append(failures)
            common = common_formulas(lists)
            need(common <= set(CASES), f'uncovered phase {q}, {mu}, {common}')


def verify_affine(exe, file, cases=CASES, scale=64, minimum=U_MIN, mode="--five",
                  remaining=None, limit=None):
    """Apply the exponent test for n = A U / scale + B (Sections 11–14, 17 and 18)."""
    rows = [tuple(map(int, line.split())) for line in Path(file).read_text().splitlines()]
    commands = []
    for case, a, p, d in rows:
        need(0 <= case < len(cases), 'invalid case')
        A, B, mu = cases[case]
        if p:
            lower = (A*10000-int(B < 0))//scale
            # Verify the closed bin at both endpoints of 0 <= 1/U <= 1/minimum.
            need(lower*scale <= A*10000 <= (lower+1)*scale and
                 lower*scale*minimum <= 10000*(A*minimum+B*scale)
                 <= (lower+1)*scale*minimum, "band displacement")
            commands.append(f'{lower} {lower+1} {a} {p} {d}\n')
        else:
            need(3 <= a <= 255 and a % 2 and d == 0, 'invalid factor')
    output = subprocess.check_output([exe, mode], input=''.join(commands), text=True)
    need(len(output.splitlines()) == len(commands), 'missing family result')
    results = iter(output.splitlines())
    clauses = [[] for _ in cases]
    for case, a, p, d in rows:
        A, B, mu = cases[case]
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
            # M=mu+4t. Test 2^mu*(A-scale*b)*16^t + scale*B mod h.
            x = (A-scale*b)*(1 << mu) % h
            values = [x]
            while x*16 % h != values[0]:
                x = x*16 % h
                values.append(x)
            for i, v in enumerate(values):
                if ((v+scale*B) % h == 0) == bool(p):
                    clause.add((len(values), i))
        clauses[case].append(sorted(clause))
    for i, group in enumerate(clauses):
        message = f'uncovered size-{isqrt(scale)} case {i}'
        if remaining and i in remaining:
            for t in range(630):
                bound = limit if t in remaining[i] else None
                need(incompatible(group, t, 630, bound), f'{message} at t = {t} mod 630')
        else:
            need(incompatible(group), message)


if __name__ == '__main__':
    try:
        verify_affine(sys.argv[1], sys.argv[2])
        verify_phases()
    except (ValueError, IndexError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f'Rejected valuation-five certificate: {error}')
    print('Verified size-8 witnesses and all 18 exceptional families')
