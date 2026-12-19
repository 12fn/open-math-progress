"""Shared phase bounds for Sections 12–14, 17 and 18.

The independent extrema and integer scaling adapt the calculations in
the referee's audit-astra/phases.py to the size-16 through size-256 cases.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
from math import gcd
import subprocess

from check_four import need, valuation
from check_five import common_formulas


def minimum_M(e):
    # Theorem 2, or Theorem 20 for e >= 9.
    return e + (35 if e >= 9 else 30)


def cutoff(e):
    return e + 10 + max(0, e-8)


def lift(point, move):
    """Inverse pour, with denominator doubled."""
    i, j = move
    result = [2*v for v in point]
    result[i] -= point[i]
    result[j] += point[i]
    return tuple(result)


def lines(depth, a):
    """Pull back every tie, forcing the first pour to double y against x."""
    edges = set()
    for i in range(3):
        p = tuple(2*int(r == i) for r in range(3))
        q = tuple(int(r != i) for r in range(3))
        edges.add((p, q))
    for length in range(1, depth+1):
        H = 1 << length
        for p, q in edges:
            x, y, _ = lift(p, (1, 0))
            X, Y, _ = lift(q, (1, 0))
            if x == X:
                continue
            u, v, w = 2*H*(y-Y), 2*H*(X-x), X*y-x*Y
            g = gcd(u, v, w) * (1 if v > 0 else -1)
            yield length, min(x, X), max(x, X), u//g, v//g, w//g
        if length < depth:
            # After the dyadic ratios only k < e-2 matters. Numerators cannot
            # decrease and the forced final inverse at least doubles x.
            edges = {(lift(p, move), lift(q, move))
                     for p, q in edges if length < a.bit_length()-1 or min(p[0], q[0]) <= a//5
                     for move in permutations(range(3), 2)}


@cache
def reversals(e):
    """Early forbidden residues and dyadic reversal ratios."""
    a = 1 << (e-2)
    depth = e-2 if e >= 9 else 2*e-5
    small = {3: set(), 7: set()}
    ratios = [set() for _ in range(e+1)]
    for length, low, high, u, v, w in lines(depth, a):
        if length <= e-2 and w == 0 and -v < u < 0:
            ratio = F(-u, v)
            if (ratio.denominator & (ratio.denominator-1)) == 0:
                need((a//2) % ratio.denominator == 0, "reversal denominator")
                ratios[length].add(ratio)
        if e >= 9:
            continue  # full early enumeration by check_reversals.cpp
        for k in range(max(0, e-length), e-2):
            T = 1 << k
            if v*T % (4*a):
                continue
            for ell in range(max(length, e-k), depth+1):
                # x/n lies between low and high in units of 1/(2*2^length).
                R = 1 << (k+ell-e+2)
                if 5*R*low > (2 << length) or 28*R*high < (10 << length):
                    continue
                for C in small:
                    if e >= 7:
                        # y/x - T*c*n/x lies in [-T, 1/1000].
                        coeff = 5*a*w-T*C*v
                        if max(25*coeff, 28*coeff)*R < 25*a*(u-T*v):
                            continue
                        if 1000*min(25*coeff, 28*coeff)*R > 25*a*(1000*u+v):
                            continue
                    # 4a w q = v T b modulo the 2-part of av.
                    for r in range(1, a, 2):
                        if (4*a*w-v*T*r) % (a*(v & -v)) == 0:
                            small[C].add(r)
    return small, ratios


def events(e, C, k, ell):
    """Return (m, m2, d, rho) with d = 10 D. Direct ties and reversals."""
    T = 1 << k
    a = 1 << (e-2)
    ratios = {F(1)}
    if 1 <= ell <= e-2:
        for length in range(1, ell+1):
            ratios |= reversals(e)[1][length]
    limit = 90 << (e-6)
    if e == 10:
        limit = min(limit, (6*a) >> ell)  # sharper bound from (27)
    for d in range(-limit, limit+1):
        m2, rem = divmod(2*C*(T//a)-d, 5)
        if rem or not 0 <= m2 <= 2*T:
            continue
        need(d, 'zero offset')
        if m2 % 2:
            yield m2//2, m2, d, F(0)
        else:
            for r in ratios:
                if m2 < 2*T:
                    yield m2//2, m2, d, -r
                if m2:
                    yield m2//2-1, m2, d, r


@cache
def ends(m, f):
    """Possible T*d_i with f pair moves still to come."""
    start = (m >> f) << f
    return start, start + (1 << f)


@cache
def short_tests(e, C):
    a = 1 << (e-2)
    tests = []
    for k in range(e-2, cutoff(e)):
        T = 1 << k
        for ell in range(e+1):
            H = 1 << ell
            for m, m2, d, rho in events(e, C, k, ell):
                # 10 a T theta = base + z*(nu-5).
                z = d*T*H
                base = 2*C*T + 5*z + int(10*a*rho) - a*d
                bound = 10*a*T
                if min(5*base, 5*base+3*z)*1000 > 5005*bound:
                    continue
                if max(5*base, 5*base+3*z)*1000 < -5*bound:
                    continue
                P = min(k, e-1+valuation(m2))
                j0 = minimum_M(e)-k-ell
                if e == 10:
                    denominator = (F(m2, 2)+rho).denominator
                    P = min(P, j0-(denominator.bit_length()-1))
                need(j0 >= P > 0 and ((F(m2, 2)+rho)*2**j0) % 2**P == 0,
                     'short-phase precision')
                tests.append((T, m, m2, z, base, P, j0))
    return tests


@cache
def extrema(m, positive, bits, limit, residue, remaining):
    """Extreme final digit and extreme sum at j0, optimized separately."""
    if bits == 0:
        end = ends(m, limit)[int(positive)]
        return end, ((1 << remaining)-1)*end
    choose = max if positive else min
    best = None
    for f in range(limit+1):
        for digit in ends(m, f):
            if (residue-digit) % 2:
                continue
            rest = ((residue-digit)//2) % (1 << (bits-1))
            result = extrema(m, positive, bits-1, f, rest, remaining-1)
            if result is not None:
                end, total = result
                total = 2*total+digit
                best = ((end, total) if best is None else
                        (choose(end, best[0]), choose(total, best[1])))
    return best


@cache
def short(e, C, Q, h):
    a = 1 << (e-2)
    b = (4*C*Q+h)//5
    cap = 0
    for T, m, m2, z, base, P, j0 in short_tests(e, C):
        w = (T*b//a-2*m2*Q) % (1 << P)
        if e == 10 and w:
            # From position s onwards the interval at f=s encloses all digits.
            s = valuation(w)
            end = ends(m, s)[int(z > 0)]
            total = (2**s-1)*T*int(z > 0) + (2**j0-2**s)*end
            if (10*a*end-base)*z <= 0 and (10*a*total-2*T*h-base*2**j0)*z <= 0:
                continue
        result = extrema(m, z > 0, P, T.bit_length()-1, w, j0)
        if result is None:
            continue
        end, total = result
        need((10*a*end-base)*z <= 0, 'positive short-phase slope')
        cap = max(cap, F((10*a*total-2*T*h-base*2**j0)*(1 << (minimum_M(e)-j0)), z))
    return cap


@cache
def create_ranks(e, C, m, k, P):
    T = 1 << k
    a = 1 << (e-2)
    scale = 256 if e == 6 else 8192
    radius = 9 << (e-6)
    ranks = []
    early = 13 if e >= 7 and k >= (26 if e == 10 else 25) else 8
    need(k-P >= early, "rank precision")
    for r in range(early):
        left = m >> (k-r)
        need(left == C*2**r//(5*a), 'early rank')
        ranks.append([(scale*5*a*(left+b)//2**r-scale*C, 0, 0, 0) for b in (0, 1)])
    radius_units = (scale*5*a >> early) + (scale*5*a*radius+T-1)//T
    ranks.append([(0, 0, radius_units, 0)])
    for f in reversed(range(P)):
        ranks.append([(0, scale*(5*a*v-C*T), 0, v % 2**P) for v in ends(m, f)])
    return ranks


@cache
def long_tests(e, C, mu, j):
    a = 1 << (e-2)
    scale = 256 if e == 6 else 8192
    J = 1 << j
    tests = []
    for ell in range(e+1):
        H = 1 << ell
        k = max(cutoff(e), minimum_M(e)-j-ell)
        k += (mu-j-ell-k) % 4
        T = 1 << k
        for m, m2, d, rho in events(e, C, k, ell):
            term = (F(m2, 2)+rho)*J
            if term.denominator != 1:
                continue
            P = min(e+2, e-1+valuation(m2))
            # scale*5a*J*(theta-c) = z*nu + bias/T
            z = (scale//2)*d*J*H
            bias = int(scale*(5*a*rho-a*d//2)*J)
            lo, hi = sorted((25*z, 28*z))
            if 5*(scale*(1-10*a-C*J)*T-max(bias, 0)) > hi*T:
                continue
            if 5*(scale*(5*a*J-1-C*J)*T-min(bias, 0)) < lo*T:
                continue
            if e == 10:
                # Root range test independent of Q when the two valuations differ.
                s1, s2 = 1+valuation(m2), valuation(int(term))
                s = min(s1, s2)
                if s1 != s2 and s < min(P, j):
                    cost = (J-2**s)*(2**s+144)*scale*5*a
                    bot = scale*(1-10*a-C*2**s)*T+min(0, -cost-bias)
                    top = scale*(5*a*2**s-1-C*2**s)*T+max(0, cost-bias)
                    if 5*bot > hi*T or 5*top < lo*T:
                        continue
            # A digit adds center + offset/T +/- radius and consumes
            # the last component of the tuple from W modulo 2^P.
            ranks = create_ranks(e, C, m, k, P)
            tests.append((T, H, m2, P, z, bias, lo, hi, ranks, int(term)))
    return tests


def long(e, C, Q, h, mu, j, intervals):
    a = 1 << (e-2)
    scale = 256 if e == 6 else 8192
    radius = 9 << (e-6)
    minimum = 1 << (minimum_M(e))
    J = 1 << j
    for T, H, m2, P, z, bias, lo, hi, ranks, term in long_tests(e, C, mu, j):
        w = (term-2*m2*Q) % 2**P

        def visit(i, first, y, off, err, res):
            if res % (1 << i):
                return
            left = J-(1 << i)
            # Deductions from the first nonzero bit of the remaining W.
            early, cost = left, 0
            if res:
                s = valuation(res)
                early = min(J, 1 << s)-(1 << i)
                cost = (left-early)*(2**(s-i)+radius)*scale*5*a
            bot = (y-err-scale*C*early)*T + min(0, off-bias-cost)
            top = (y+err+scale*(5*a-C)*early)*T + max(0, off-bias+cost)
            # All later digits stay inside the first allowed rank's
            # interval. The intermediate group and every later rank
            # are covered by the same symmetric error.
            if first and left:
                start, end = ranks[first][0], ranks[first][-1]
                bot = max(bot, (y-err+(start[0]-start[2])*left)*T
                          + min(0, off-bias+start[1]*left))
                top = min(top, (y+err+(end[0]+end[2])*left)*T
                          + max(0, off-bias+end[1]*left))
            if 5*bot > hi*T or 5*top < lo*T:
                return
            if not left:
                if res:
                    return
                slope = F(y, z)
                B = F((off-bias)*H*J, z)
                if err:
                    need(e >= 8, 'positive long-phase radius')
                    enclosure = F(err, abs(z))
                    intervals.add((slope-enclosure+min(0, B/minimum),
                                   slope+enclosure+max(0, B/minimum)))
                    return
                if slope <= 5 and (slope-5)*minimum+B < 4*a:
                    return
                if slope >= F(28, 5) and (slope-F(28, 5))*minimum+B >= 0:
                    return
                if B.denominator == 1 and slope.denominator & (slope.denominator-1):
                    return
                if (slope*minimum) % (4*a*a) == 0:
                    if (B-4*a*Q) % (4*a*a) or (slope*T*J*H+B-4*a*Q) % 5:
                        return
                yield (a*a*slope, B, mu)
                return
            seen = set()
            for rank in range(first, len(ranks)):
                for digit in ranks[rank]:
                    if digit in seen:
                        continue  # least rank permits every later continuation
                    seen.add(digit)
                    dy, do, de, v = digit
                    yield from visit(i+1, rank, y+(dy << i), off+(do << i),
                                     err+(de << i), (res-(v << i)) % 2**P)

        yield from visit(0, 0, scale*(-h-C), 0, 0, w)


def possible_common(lists, bands, scale, minimum):
    """A simultaneous failure needs at least one exact formula."""
    exact = common_formulas(lists, scale, minimum)  # includes separation check
    if not any(bands):
        return exact
    need(not all(bands) or any(all(u < v or w < l for l, u in x for v, w in y)
                               for x, y in combinations(bands, 2)),
         'overlapping error intervals')
    result = set()
    for formula in set.union(*lists):
        A, B, _ = formula
        lo = F(A, scale) + min(0, F(B, minimum))
        hi = F(A, scale) + max(0, F(B, minimum))
        if all(formula in exacts or any(l <= hi and u >= lo for l, u in intervals)
               for exacts, intervals in zip(lists, bands)):
            result.add(formula)
    return result


def verify_group(e, table, forbidden):
    """Return every simultaneous exception for this group of Q values."""
    a = 1 << (e-2)
    found = set()
    for Q, phases in table.items():
        for mu, choices in enumerate(phases):
            need(choices, 'empty phase')
            lists, bands = [], []
            for C, h in choices:
                need(C == 3 or (C == 7 and e >= 7), 'invalid slope')
                b, rem = divmod(4*C*Q+h, 5)
                need(-5*a < h < 10*a and rem == 0 and b % 2, 'invalid choice')
                need(b*pow(Q, -1, a) % a not in forbidden[C], 'early reversal')
                cap = int(short(e, C, Q, h))
                failures = {(5*a*a, d, mu) for d in range(4*a*Q, cap+1, 20*a*a)}
                intervals = set()
                for j in range(cutoff(e)-1):
                    failures.update(long(e, C, Q, h, mu, j, intervals))
                lists.append(failures)
                bands.append(intervals)
            found.update(possible_common(lists, bands, a*a, 1 << minimum_M(e)))
    return found


def verify_phases(e, table, cases, forward=None):
    a = 1 << (e-2)
    need(e in (6, 7, 8, 9), "unsupported valuation")
    need(set(table) == {q for q in range(5*a) if gcd(q, 5*a) == 1}, 'residues')
    need(all(len(phases) == 4 for phases in table.values()), 'missing phase')
    if e == 9:
        need(forward is not None and set(forward) == {3, 7}, 'missing reversal tests')
        # Group by Q mod 8 for reuse of the cached prefix calculations.
        groups = [{q: row for q, row in table.items() if q % 8 == r}
                  for r in (1, 3, 5, 7)]
        with ProcessPoolExecutor(max_workers=4) as pool:
            jobs = [pool.submit(verify_group, e, group, forward) for group in groups]
            found = set.union(*(job.result() for job in jobs))
    else:
        forbidden, _ = reversals(e)
        found = verify_group(e, table, forbidden)
    need(found == set(cases), f'unexpected size-{a} cases {found ^ set(cases)}')


def ten_leaves(executable, C, mu, choices):
    """Run the Section 12.2 recursion in batches for Section 18."""
    records = []
    for j in range(21):
        for T, H, m2, P, z, bias, _, _, ranks, term in long_tests(10, C, mu, j):
            fields = [j, T, H, m2, P, z, bias, term, len(ranks)]
            for rank in ranks:
                fields.append(len(rank))
                for digit in rank:
                    fields.extend(digit)
            records.append(' '.join(map(str, fields)))
    header = f'{C} {len(records)} {len(choices)}'
    data = '\n'.join([header, *records, *(f'{Q} {h}' for Q, h in choices)]) + '\n'
    result = subprocess.check_output([executable], input=data, text=True)
    lines = iter(result.splitlines())
    for Q, h in choices:
        count = int(next(lines))
        need(count >= 0, 'negative leaf count')
        exact, bands = set(), set()
        for _ in range(count):
            y, z, off, err, T, H, J = map(int, next(lines).split())
            if not err:
                # z*n = y*U + off*H*J. Clear denominators before reduction.
                power = min(45+valuation(y), 18+valuation(z))
                if (off*H*J-z*1024*Q) % 2**power or ((y*T+off)*H*J-z*1024*Q) % 5:
                    continue
            slope, B = F(y, z), F(off*H*J, z)
            if err:
                enclosure = F(err, abs(z))
                bands.add((slope-enclosure+min(0, B/2**45),
                           slope+enclosure+max(0, B/2**45)))
                continue
            if slope <= 5 and (slope-5)*2**45+B < 1024:
                continue
            if slope >= F(28, 5) and (slope-F(28, 5))*2**45+B >= 0:
                continue
            if B.denominator == 1 and slope.denominator & (slope.denominator-1):
                continue
            if (slope*2**45).denominator == 1 and B.denominator != 1:
                continue
            exact.add((65536*slope, B, mu))
        yield Q, h, exact, sorted(bands)
    need(next(lines, None) is None, 'extra leaf data')


def ten_common(lists, bands):
    """Check separation, then intersect all the closed interval unions."""
    scale, minimum = 65536, 1 << 45
    formulas = set.union(*lists)
    slopes = sorted({A for A, _, _ in formulas})
    if len(slopes) > 1:
        offsets = [B for _, B, _ in formulas]
        gap = min(b-a for a, b in zip(slopes, slopes[1:]))
        if gap*minimum <= scale*(max(offsets)-min(offsets)):
            common_formulas(lists, scale, minimum)  # full pair test if needed
    possible = bands[0]
    for other in bands[1:]:
        possible = [(max(l, v), min(u, w)) for l, u in possible for v, w in other
                    if l <= w and v <= u]
        if not possible:
            break
    need(not possible, 'overlapping error intervals')
    for formula in formulas:
        A, B, _ = formula
        lo = F(A, scale) + min(0, F(B, minimum))
        hi = F(A, scale) + max(0, F(B, minimum))
        if all(formula in exact or any(l <= hi and u >= lo for l, u in intervals)
               for exact, intervals in zip(lists, bands)):
            yield formula


def verify_ten(table, cases, reversals_exe, prefixes_exe):
    need(set(table) == {q for q in range(1280) if gcd(q, 1280) == 1}, 'residues')
    need(all(len(phases) == 4 and all(phases) for phases in table.values()),
         'missing choices')
    forbidden = {}
    for line in subprocess.check_output([reversals_exe, '--ten'], text=True).splitlines():
        C, *bad = map(int, line.split())
        forbidden[C] = set(bad)
    need(set(forbidden) == {7, 13, 27}, 'missing reversal tests')
    found = set()
    for mu in range(4):
        groups = {7: [], 13: [], 27: []}
        for Q, phases in table.items():
            for C, h in phases[mu]:
                need(C in groups and -1280 < h < 2560, 'invalid choice')
                b, rem = divmod(4*C*Q+h, 5)
                need(rem == 0 and b % 2, 'invalid initial contents')
                need(b*pow(Q, -1, 256) % 256 not in forbidden[C], 'early reversal')
                groups[C].append((Q, h))
        results = {}
        for C, choices in groups.items():
            if not choices:
                continue
            for Q, h, exact, bands in ten_leaves(prefixes_exe, C, mu, choices):
                cap = int(short(10, C, Q, h))
                exact.update((327680, d, mu) for d in range(1024*Q, cap+1, 1310720))
                results[Q, C, h] = exact, bands
        for Q, phases in table.items():
            lists, bands = zip(*(results[Q, C, h] for C, h in phases[mu]))
            found.update(ten_common(lists, bands))
    need(found == set(cases), f'unexpected size-256 cases {found ^ set(cases)}')
