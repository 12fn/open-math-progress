"""Exact covering problems in linear integer arithmetic, solved with z3 (package z3-solver).

A covering problem consists of a set P of integer points and a list of regions. A region is
    {point : side forms >= 0, and there is an integer y of given parity, and integers u, with all forms >= 0},
where every form is linear with integer coefficients. The question is whether the regions cover P.

Auxiliary integers u that have only coefficients -1, 0, 1 are eliminated exactly: u exists if and only if
each lower bound is at most each upper bound. For y write y = 2z + parity. Then the region says that some
integer z satisfies finitely many conditions c*z + g >= 0, where g is a linear form in the point.

covered(...) keeps a set S of points that contains every uncovered point of P. It starts with S = P. As
long as S is not empty, it takes a point of S and a region that contains the point. There is then a z which
is the least or the greatest solution of one of the conditions, that is z = ceil(-g/c) or z = floor(g/-c).
This z is a function q of the point. An uncovered point violates some condition at z = q, so this may be
added to the definition of S. The answer "covered" is given only when z3 proves that S is empty.
"""
import sys
try:
    from z3 import And, Int, IntVal, Not, Or, SolverFor, sat, simplify, unsat
except ImportError:
    sys.exit("This check needs z3: python3 -m pip install -r requirements.txt")


def need(ok, what):
    """Stop with an error. Unlike an assert statement this cannot be switched off."""
    if not ok:
        sys.exit("FAILED: " + str(what))


class Lin:
    """Integer linear form: a dictionary of coefficients and a constant."""
    def __init__(self, coef=None, const=0):
        self.coef = {v: c for v, c in (coef or {}).items() if c}
        self.const = const

    def __add__(self, other):
        if not isinstance(other, Lin):
            other = Lin(None, other)
        coef = dict(self.coef)
        for v, c in other.coef.items():
            coef[v] = coef.get(v, 0) + c
        return Lin(coef, self.const + other.const)
    __radd__ = __add__

    def __mul__(self, m):
        return Lin({v: c * m for v, c in self.coef.items()}, self.const * m)
    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def key(self):
        return tuple(sorted(self.coef.items())), self.const


def var(name):
    return Lin() if name == "0" else Lin({name: 1})


class Problem:
    """One covering problem. `equal` holds substitutions, used to remove variables that others determine."""
    def __init__(self):
        self.equal, self.ints, self.constraints, self.regions, self.q = {}, {}, [], [], {}

    def reduce(self, form):
        while True:
            v = next((v for v in form.coef if v in self.equal), None)
            if v is None:
                return form
            c = form.coef[v]
            form = form - Lin({v: c}) + c * self.equal[v]

    def z3(self, form):
        form = self.reduce(form)
        out = IntVal(form.const)
        for v, c in form.coef.items():
            out = out + c * self.ints.setdefault(v, Int(v))
        return simplify(out)

    def region(self, forms, parity, eliminate=(), side=()):
        for u in eliminate:
            lower, upper, rest = [], [], []
            for f in forms:
                c = f.coef.get(u, 0)
                need(c in (-1, 0, 1), "coefficient of " + u)
                (rest if c == 0 else lower if c == 1 else upper).append(f - Lin({u: c}))
            forms = rest + [lo + up for lo in lower for up in upper]    # -lo <= u <= up
        rows = {}
        for f in forms:
            c = f.coef.get("y", 0)
            g = self.reduce(f - Lin({"y": c}) + c * parity)
            rows[(2 * c,) + g.key()] = (2 * c, g)
        self.regions.append((list(side), list(rows.values())))

    def value(self, form, point):
        form = self.reduce(form)
        return form.const + sum(c * point[v] for v, c in form.coef.items())

    def choices(self, region, point):
        side, rows = region
        if any(self.value(f, point) < 0 for f in side):
            return
        rows = [(c, g, self.value(g, point)) for c, g in rows]
        for c, g, v in rows:
            if c:
                z = -(v // c) if c > 0 else v // -c
                if all(d * z + w >= 0 for d, _, w in rows):
                    yield abs(c), c, g
        need(any(c for c, _, _ in rows), "region without a bound for y")

    def covered(self, minutes=10):
        """Return None if the regions cover all points that satisfy the constraints, else a point or 'unknown'."""
        solver = SolverFor("QF_LIA")
        solver.set("timeout", 60000 * minutes)
        solver.add(self.constraints)
        while True:
            answer = solver.check()
            if answer == unsat:
                return None
            if answer != sat:
                return "unknown"
            model = solver.model()
            point = {v: model.eval(i, model_completion=True).as_long() for v, i in self.ints.items()}
            best = min(((size, (c,) + g.key() not in self.q, j, c, g.key(), g)
                        for j, region in enumerate(self.regions)
                        for size, c, g in self.choices(region, point)), default=None, key=lambda t: t[:5])
            if best is None:
                return point
            _, fresh, j, c, key, g = best
            if fresh:
                q = self.q[(c,) + key] = Int("q%d" % len(self.q))
                solver.add(c * q + self.z3(g) >= 0, (c * (q - 1) if c > 0 else c * (q + 1)) + self.z3(g) < 0)
            q = self.q[(c,) + key]
            side, rows = self.regions[j]
            solver.add(Or([self.z3(f) < 0 for f in side] + [d * q + self.z3(h) < 0 for d, h in rows]))
