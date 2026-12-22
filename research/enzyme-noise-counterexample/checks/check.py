"""Check the certificate using integer polynomial arithmetic and exact fractions.

No solver, CAS, network access, or nonstandard imports.
Coefficients in ascending order. The first and second raw moment
denominators are fixed at 2x and 2x^2(x+2), respectively.
"""
from fractions import Fraction
from pathlib import Path
import json
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def polynomial(p):
    require(type(p) is list and p and all(type(i) is int for i in p)
            and (len(p) == 1 or p[-1] != 0), "noncanonical polynomial")
    return tuple(p)


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(*ps):
    out = [0] * max(map(len, ps))
    for p in ps:
        for i, c in enumerate(p):
            out[i] += c
    return trim(out)


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            out[i+j] += c*d
    return trim(out)


def sub(p, q):
    return add(p, tuple(-c for c in q))


def derivative(p):
    return trim([i*p[i] for i in range(1, len(p))] or [0])


def value(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def fraction(pair):
    require(type(pair) is list and len(pair) == 2
            and all(type(k) is int for k in pair) and pair[1] > 0, "bad fraction")
    f = Fraction(*pair)
    require([f.numerator, f.denominator] == pair, "unreduced fraction")
    return f


def check(c):
    require(set(c) == {"edges", "first", "second", "scaled",
                       "difference", "derivative_numerator"}, "wrong keys")
    # Fix the kinetic specification independently of the moment data.
    x = (0, 1)
    one = (1,)
    two = (2,)
    expected = {("A","U"): x, ("B","V"): x, ("A","B"): one, ("B","A"): one,
                ("V","W"): two, ("U","P"): one, ("W","P"): two}
    edges = {(i,j): polynomial(r) for i,j,r in c["edges"]}
    require(len(edges) == len(c["edges"]) and edges == expected, "wrong kinetics")

    # Traverse the graph augmented by a binding counter.
    reached = {("A", 0)}
    todo = list(reached)
    while todo:
        i, n = todo.pop()
        if i == "P":
            require(n == 1, "wrong binding count")
        for (k,j), rate in edges.items():
            if i == k:
                state = (j, n + (rate == x))
                require(state[1] <= 1, "rebinding")
                if state not in reached:
                    reached.add(state)
                    todo.append(state)
    require(reached == {(i, int(i not in "AB")) for i in "ABUVWP"}, "reachability")

    states = "ABUVW"
    def read(name):
        require(set(c[name]) == set(states), "state set")
        return {**{i: polynomial(c[name][i]) for i in states}, "P": (0,)}
    m, s = read("first"), read("second")
    # For any numerator f, accumulate outgoing flux differences.
    def flux(i, f):
        return add(*(mul(rate, sub(f[i], f[j]))
                     for (k,j), rate in edges.items() if k == i))
    h = (2,1)  # x+2
    for i in states:
        require(flux(i, m) == mul(two, x), "first moment " + i)
        require(flux(i, s) == mul(mul(two, mul(x, h)), m[i]), "second moment " + i)
    require(m["A"] == (2,2), "mean law")

    # F=x^2 Var(T) = N/(4h), where N = 2s_A - h m_A^2 in numerator units.
    N = sub(mul(two, s["A"]), mul(h, mul(m["A"], m["A"])))
    require(N == sub(mul((4,0,4), h), (0,0,2)), "conditional variance mismatch")
    require(len(c["scaled"]) == 4, "four points needed")
    vals = list(map(fraction, c["scaled"]))
    for i, y in enumerate(vals, start=1):
        require(4*value(h, i)*y == value(N, i), "scaled point " + str(i))
    for _ in range(3):
        vals = [b-a for a,b in zip(vals, vals[1:])]
    require(vals[0] == fraction(c["difference"]) != 0, "third difference")
    # Differentiate N/(4h^k), with h'=1, three times.
    for k in (1,2,3):
        N = sub(mul(h, derivative(N)), mul((k,), N))
    require(N == mul((4,), polynomial(c["derivative_numerator"])) == (48,),
            "third derivative")
    return "PASS: one binding, both moment systems, scaled variance, difference 1/30, derivative 12/(x+2)^4"


def load(path):
    return json.loads(Path(path).read_text(encoding="utf8"))


if __name__ == "__main__":
    print(check(load(sys.argv[1] if len(sys.argv) > 1 else "certificate.json")))
