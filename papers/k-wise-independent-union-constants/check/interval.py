"""Interval arithmetic with rigorous rounding, standard library only. The module decimal rounds + - * / in a chosen direction.
Its exp and ln are correctly rounded to nearest, so one step down or up encloses the true value."""
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN

DN = Context(prec=40, rounding=ROUND_FLOOR)
UP = Context(prec=40, rounding=ROUND_CEILING)
NE = Context(prec=40, rounding=ROUND_HALF_EVEN)


class I:
    """A closed interval [a, b] with decimal end points."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        self.a = DN.create_decimal(a)
        self.b = UP.create_decimal(a if b is None else b)
        assert self.a <= self.b

    def __add__(self, o):
        o = iv(o)
        return I(DN.add(self.a, o.a), UP.add(self.b, o.b))

    def __neg__(self):
        return I(self.b.copy_negate(), self.a.copy_negate())

    def __sub__(self, o):
        return self + (-iv(o))

    def __rsub__(self, o):
        return iv(o) + (-self)

    def __mul__(self, o):
        o = iv(o)
        pairs = [(x, y) for x in (self.a, self.b) for y in (o.a, o.b)]
        return I(min(DN.multiply(x, y) for x, y in pairs), max(UP.multiply(x, y) for x, y in pairs))

    def __truediv__(self, o):
        o = iv(o)
        assert o.a > 0 or o.b < 0
        pairs = [(x, y) for x in (self.a, self.b) for y in (o.a, o.b)]
        return I(min(DN.divide(x, y) for x, y in pairs), max(UP.divide(x, y) for x, y in pairs))

    def __rtruediv__(self, o):
        return iv(o) / self

    __radd__, __rmul__ = __add__, __mul__

    def ln(self):
        assert self.a > 0
        return I(NE.next_minus(NE.ln(self.a)), NE.next_plus(NE.ln(self.b)))

    def exp(self):
        return I(NE.next_minus(NE.exp(self.a)), NE.next_plus(NE.exp(self.b)))

    def __pow__(self, o):
        return (self.ln() * iv(o)).exp()

    def __rpow__(self, o):
        return iv(o) ** self

    def __lt__(self, o):
        return self.b < iv(o).a

    def __gt__(self, o):
        return self.a > iv(o).b

    def __repr__(self):
        return f"[{float(self.a):.8f}, {float(self.b):.8f}]"


def iv(x):
    return x if isinstance(x, I) else I(x)


# the rounding directions: 1/3 lies strictly inside its interval (exact comparison with more digits)
_t, _more = I(1) / 3, Context(prec=80)
assert _more.multiply(_t.a, 3) < 1 < _more.multiply(_t.b, 3)
