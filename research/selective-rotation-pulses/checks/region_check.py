"""Where does Conjecture 1 fail? Test of region.md with 60-digit decimal arithmetic.

Everything is divided by 2 pi: p = phi/(2 pi), times and areas in full turns.
Then only square roots occur and pi is not needed. For each point (offset d, p)

* every constant pulse is listed directly: k detuned turns, area p+j,
* every list allowed by Theorem 2 of proof.md is listed: s saturated turns of one
  sign and at most one further full turn, for every resonant winding,

and the two minima are compared with the claimed region. Written for this page by
the second AI, separately from the author's program audit-opus/region.py.
Standard library only."""
import random
import sys
from decimal import Decimal as D, getcontext

getcontext().prec = 60
ONE = D(1)
TINY = D(10)**-50


class Offset:
    def __init__(self, d):
        self.d = D(d)
        self.w = (1 + self.d**2).sqrt()
        self.L = 1/self.w                              # one saturated turn
        self.eps = 1 - self.L                          # first bound
        self.P = (1 - D(3).sqrt()*self.d)/(2*self.w)   # second bound

    def tau(self, r):
        return max(D(0), 1 - r*r).sqrt()/self.d


def constants(o, p):
    """All constant pulses that meet the gate and could be fastest: (time, area)."""
    out, best, k = [], None, 1
    while best is None or k*o.L <= best:               # k turns take at least k L
        for j in range(-k - 1, k + 2):
            a = p + j
            if abs(a) >= k:
                continue
            t = (k*k - a*a).sqrt()/o.d
            if abs(a) <= t*(1 + TINY):                 # field at most 1
                out.append((t, a))
                best = t if best is None else min(best, t)
        k += 1
    return min(out)


def candidates(o, p, exact_area=False):
    """All lists of Theorem 2, cheapest first: (time, s, sign, residual area)."""
    out, best, s = [], None, 0
    while best is None or s*o.L <= best:
        for sign in ((1, -1) if s else (1,)):
            base = p - sign*s*o.L
            if exact_area:
                js = (0,)
            else:
                m = int(-base)
                js = range(m - 2, m + 3)
            for j in js:
                r = base + j
                if abs(r) <= o.L*(1 + TINY):
                    out.append((s*o.L + o.tau(r), s, sign, r))
                    best = min(best, out[-1][0]) if best is not None else out[-1][0]
        s += 1
    return min(out)


def test(o, p, count):
    """Compare one point with parts 1 and 2 of region.md. False if they disagree."""
    two = o.L + o.tau(o.L - p)
    con, area = constants(o, p)
    low = candidates(o, p)[0]
    low_area = candidates(o, p, True)[0]
    if con < low - TINY or low_area < low - TINY:
        return False
    inside = p < min(o.eps, o.P)
    ok = (low < con - TINY) == inside
    ok &= (low_area < o.tau(p) - TINY) == (p < o.P)
    ok &= abs(low_area - min(o.tau(p), two)) < TINY
    if inside:
        ok &= abs(low - two) < TINY and abs(con - o.tau(p)) < TINY
        count["fails"] += 1
    elif p < o.eps:
        ok &= abs(low - o.tau(p)) < TINY
    else:                                              # area p or p-1, the longer one
        ok &= abs(low - o.tau(max(p, 1 - p))) < TINY
        ok &= p >= D("0.5") or area == p - 1
    count["points"] += 1
    return bool(ok)


def main(n, seed):
    rng = random.Random(seed)
    count = {"points": 0, "fails": 0}
    corner = 4*D(2).sqrt() - 3*D(3).sqrt()

    def go(o, p, what):
        if 0 < p < o.L and not test(o, p, count):
            sys.exit(f"MISMATCH {what}: offset {o.d}, phi/2pi {p}")

    for _ in range(n):
        o = Offset(repr(10**rng.uniform(-2, 1.5)))
        go(o, o.L*D(repr(rng.random())), "random")
        o = Offset(repr(rng.uniform(0.02, 0.6)))
        go(o, max(o.eps, o.P)*D(repr(rng.random())), "small angle")
        # Close to each boundary, on both sides, at distance 1e-2 down to 1e-24.
        for edge in (o.eps, o.P, D("0.5"), o.L):
            shift = D(10)**-rng.randint(2, 24)
            for sign in (1, -1):
                go(o, edge + sign*shift, "boundary")
        o = Offset(corner + D(repr(rng.uniform(-1, 1)))*D(10)**-rng.randint(1, 12))
        for edge in (o.eps, o.P):
            go(o, edge + D(repr(rng.uniform(-1, 1)))*D(10)**-rng.randint(2, 14), "corner")
    o = Offset(corner)
    top = 1 - (D(2)/3).sqrt()                          # largest angle divided by pi
    if abs(2*o.eps - top) > TINY or abs(2*o.P - top) > TINY:
        sys.exit("MISMATCH at the corner")
    # The test must notice a slightly wrong region. Move each bound by one part in 10^9.
    for name, d, factor in [("eps", "0.2", "1.000000001"), ("eps", "0.2", "0.999999999"),
                            ("P", "0.5", "1.000000001"), ("P", "0.5", "0.999999999")]:
        o = Offset(d)
        true = getattr(o, name)
        point = true*(1 + (D(factor) - 1)/2)           # between the true and the moved bound
        setattr(o, name, true*D(factor))
        if test(o, point, {"points": 0, "fails": 0}):
            sys.exit(f"a wrong bound {name} was not noticed")
    print("PASS. Four slightly wrong regions rejected.")
    print(f"PASS. {count['points']} points, {count['fails']} of them inside the region, no mismatch.")
    print(f"Largest angle {180*top:.6f} degrees at offset {corner:.6f}.")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1500, 20261222)
