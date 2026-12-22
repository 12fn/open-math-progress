"""Count the solutions of the Kuramoto equations directly, for small sizes.

This does not use the limit, the chambers or the intersection numbers of the
two proofs. It takes random data over the field with P elements, works in the
ring of Laurent polynomials in z_1,...,z_(n-1) (with z_n = 1) and finds the
dimension of the quotient by the n-1 equations. That dimension is the number
of solutions with multiplicity, for these data and this prime.

  * Upper bound. Elimination finds elements of the ideal. When every monomial
    of degree D is the leading term of one of them, the remaining monomials
    span the quotient.
  * Lower bound. On those monomials we write down the multiplication by each
    z_i and 1/z_i, and check exactly that these maps commute, that they are
    inverse to each other, that they satisfy the equations, and that the
    constant 1 generates everything.

Usage: python3 check_equations.py          all cells below
       python3 check_equations.py n r      one cell
Standard library only.
"""
import random
import sys

from count import count

P = 32003
SLOT = 60                       # bits per coefficient in a packed row


def monomials(m, degree):
    """Exponent vectors in Z^m with sum of absolute values <= degree."""
    if m == 0:
        return [()]
    return [(e, *rest) for e in range(-degree, degree + 1)
            for rest in monomials(m - 1, degree - abs(e))]


def degree(a):
    return sum(map(abs, a))


def equations(n, r, seed):
    """The n-1 equations as dictionaries exponent -> coefficient."""
    rng = random.Random(f"{n},{r},{seed}")
    V = [[rng.randrange(1, P) for _ in range(r)] for _ in range(n)]
    result = []
    for i in range(n - 1):
        f = {(0,) * (n - 1): rng.randrange(1, P)}
        for j in range(n):
            if j != i:
                k = sum(a * b for a, b in zip(V[i], V[j])) % P
                up = [0] * n
                up[i], up[j] = 1, -1
                f[tuple(up[:-1])] = k
                f[tuple(-e for e in up[:-1])] = -k % P
        result.append(f)
    return result


class Space:
    """A subspace of the Laurent polynomials of bounded degree, in echelon form."""

    def __init__(self, m, D):
        self.order = sorted(monomials(m, D), key=lambda a: (degree(a), a))
        self.index = {a: i for i, a in enumerate(self.order)}
        self.tails = {}

    def pack(self, f):
        return sum(c << (SLOT * self.index[a]) for a, c in f.items())

    def unpack(self, v):
        out, i = {}, 0
        width = SLOT // 4
        text = f"{v:x}"
        text = text.zfill(-(-len(text) // width) * width)
        for start in range(len(text) - width, -1, -width):
            c = int(text[start:start + width], 16) % P
            if c:
                out[self.order[i]] = c
            i += 1
        return out

    def leads(self, f):
        """Is the leading monomial of f already a leading term?"""
        return max(self.index[a] for a in f) in self.tails

    def insert(self, f):
        """Reduce f. Return the new basis element, or None."""
        v = self.pack(f)
        while v:
            s = (v.bit_length() - 1) // SLOT
            raw = v >> (SLOT * s)
            v ^= raw << (SLOT * s)
            c = raw % P
            if c:
                if s not in self.tails:
                    g = self.unpack(v * pow(c, -1, P) if v.bit_length() else 0)
                    self.tails[s] = self.pack(g)
                    g[self.order[s]] = 1
                    return g
                v += (P - c) * self.tails[s]
        return None

    def normal_form(self, f):
        """Write f in terms of monomials that are not leading terms."""
        v, out = self.pack(f), {}
        while v:
            s = (v.bit_length() - 1) // SLOT
            raw = v >> (SLOT * s)
            v ^= raw << (SLOT * s)
            c = raw % P
            if c:
                if s in self.tails:
                    v += (P - c) * self.tails[s]
                else:
                    out[self.order[s]] = c
        return out


def shift(f, i, e):
    return {(*a[:i], a[i] + e, *a[i + 1:]): c for a, c in f.items()}


def solve(n, r, seed=1):
    """Number of solutions with multiplicity."""
    eqs = equations(n, r, seed)
    D = 3
    while True:
        space = Space(n - 1, D)
        fresh, deferred = list(eqs), []
        while fresh:
            following = []
            for f in sorted(fresh, key=lambda f: max(map(degree, f))):
                g = space.insert(f)
                if g is not None and max(map(degree, g)) < D:
                    for i in range(n - 1):
                        for e in (1, -1):
                            h = shift(g, i, e)
                            (deferred if space.leads(h) else following).append(h)
            fresh = following
            if not fresh:
                # Products whose leading term is already known often add
                # nothing. Use them only if the checks below do not pass.
                basis = [a for i, a in enumerate(space.order) if i not in space.tails]
                if all(degree(a) < D for a in basis) and is_quotient(space, basis, eqs):
                    return len(basis)
                fresh, deferred = deferred, []
        D += 1


def is_quotient(space, basis, eqs):
    """Do the multiplication maps on the span of basis satisfy everything?"""
    m = len(eqs)
    images = {}

    def times(f, i, e):
        out = {}
        for a, c in f.items():
            key = (a, i, e)
            if key not in images:
                images[key] = space.normal_form(shift({a: 1}, i, e))
            for b, d in images[key].items():
                out[b] = (out.get(b, 0) + c * d) % P
        return {b: c for b, c in out.items() if c}

    moves = [(i, e) for i in range(m) for e in (1, -1)]
    for a in basis:
        start = {a: 1}
        once = {move: times(start, *move) for move in moves}
        for x in moves:
            for y in moves:
                if x < y:
                    left, right = times(once[x], *y), times(once[y], *x)
                    if left != right or (x[0] == y[0] and left != start):
                        return False
    for f in eqs:
        total = {}
        for a, c in f.items():
            g = {(0,) * m: 1}
            for i, e in enumerate(a):
                for _ in range(abs(e)):
                    g = times(g, i, 1 if e > 0 else -1)
            for b, d in g.items():
                total[b] = (total.get(b, 0) + c * d) % P
        if any(total.values()):
            return False
    for a in basis:
        g = {(0,) * m: 1}
        for i, e in enumerate(a):
            for _ in range(abs(e)):
                g = times(g, i, 1 if e > 0 else -1)
        if g != {a: 1}:
            return False
    return True


CELLS = [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3),
         (5, 1), (5, 2), (5, 3), (6, 1), (6, 2)]

if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        raise SystemExit("Usage: python3 check_equations.py [n r]")
    cells = [tuple(map(int, sys.argv[1:]))] if len(sys.argv) == 3 else CELLS
    for n, r in cells:
        found = solve(n, r)
        print(f"n={n} r={r}: {found} solutions, formula {count(n, r)}", flush=True)
        if found != count(n, r):
            raise ArithmeticError((n, r, found, count(n, r)))
