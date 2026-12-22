"""Exact arithmetic for the worked examples. No simulation."""
from fractions import Fraction as F

r, a = F(3, 4), F(1, 6)
b = (1+a)/(1+r)
d = (1-r)/r**2
assert d == b*b == F(4, 9) and b < r
assert r+r*r-1 == F(5, 16)


def play(f, w, rounds, first=None):
    """Propagate all paths, including absorbed paths, in current goal units."""
    paths = {f: F(1)}
    for j in range(rounds):
        after = {}
        for x, mass in paths.items():
            if x == 0 or x >= 1:
                after[x] = after.get(x, 0) + mass
                continue
            s = first if j == 0 and first is not None else min(x, (1+a-x)/r)
            assert 0 <= s <= x
            for z, prob in [((x+r*s)/(1+a), w), ((x-s)/(1+a), 1-w)]:
                after[z] = after.get(z, 0) + mass*prob
        assert sum(after.values()) == 1
        paths = after
    return sum(m for x, m in paths.items() if x >= 1), 1-paths.get(0, 0)


def margin(w):
    assert F(1, 2) < w <= 1/(1+r)
    assert play(d, w, 2) == (w*w, w*w)
    return (1-w)**2*w*w - w*(2*w-1)


for w, lhs, rhs in [(F('.55'), '.06125625', '.055'), (F('.57'), '.06007401', '.0798')]:
    assert margin(w) == F(lhs)-F(rhs) and F(rhs) == w*(2*w-1)
assert margin(F('.55495')) > 0 > margin(F('.55496'))
w = F('.57')
f = F(199, 300)
assert play(f, w, 7, F(1, 2))[0] == F('.430405748451')
assert play(f, w, 15)[1] == F('.429707209602882742660067939793')
assert F('.430405748451') - F('.429708') > F('.000697')
# The other bet comes from the lower bound in Theorem 6.
t = (1-b)/(r*b)
assert b*b < t == b
delta = -margin(w)
assert delta == F('.01972599')
lo = w**5*(1-w)*delta
hi = (1+a)*w*(1-w)*delta/(a*b*b*(2*w-1))
assert lo == F('.00051036577447684149') and hi == F('.5439195167625')
f, s = F(1252, 2187), F(3308, 6561)
hit, cap = play(f, w, 24, s)
base, top = play(f, w, 24)
assert hit == cap and base == top and hit-base == lo
print("Exact examples passed. Switch in (0.55495, 0.55496). Both improving bets checked.")
