"""Writes the three formulas behind Section 4 of the paper in DIMACS form. check.py tests them with separate code.

face3  A face with the free places 1, 2, 3 and the labels 1, 2, 3. Colours f(p, l) and g(p, l) from 1..5, different for near pairs.
       Every colour occurs as a value of f and as a value of g. (Lemma 13 (a): impossible.)
face4  A face with the free places 1, 2, 3, 4 and the labels 1, 2, 3, 4. Colours as before.
       The number of simplices of z_0 with the colours {1,...,5} without b is odd, for each b. (Lemma 13 (b): impossible.)
h4     A proper colouring of the graph H_4 with 5 colours. (Impossible.)

Numbers of the variables: the values are listed in the order f before g, then corners in the order of product((0, 1), repeat=n), then labels.
Variable 5 * i + c says that value number i (from 0) is the colour c (from 1 to 5). For h4 there is one list only, c(p, l). Later numbers are auxiliary.
Usage: python3 formulas.py face3 > face3.cnf"""
import sys
from itertools import combinations, permutations, product

K = 5


def near(p, l, q, m):
    D = [i for i in range(len(p)) if p[i] != q[i]]
    return len(D) <= 1 or len(D) == 2 and {l, m} == set(D)


class Formula:
    def __init__(self):
        self.n, self.clauses = 0, []

    def new(self):
        self.n += 1
        return self.n

    def add(self, *clause):
        self.clauses.append(clause)

    def colour(self):
        """five new variables, exactly one of them true"""
        x = [self.new() for _ in range(K)]
        self.add(*x)
        for a, b in combinations(x, 2):
            self.add(-a, -b)
        return x

    def names(self, values):
        """colours may be renamed: a colour b > 1 occurs in this list only after the colour b - 1"""
        for i, x in enumerate(values):
            for b in range(1, K):
                self.add(-x[b], *(y[b - 1] for y in values[:i]))

    def text(self):
        return f"p cnf {self.n} {len(self.clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in self.clauses)


def two_sides(n):
    F = Formula()
    V = [(p, l) for p in product((0, 1), repeat=n) for l in range(n)]
    f = {v: F.colour() for v in V}
    g = {v: F.colour() for v in V}
    for v in V:
        for w in V:
            if near(*v, *w):
                for a, b in zip(f[v], g[w]):
                    F.add(-a, -b)
    corners = [(0,) * n] + [tuple(int(i == j) for i in range(n)) for j in reversed(range(n))]
    F.names([h[p, 0] for p in corners for h in (f, g)])         # label 1, the lowest corner and its neighbours
    return F, f, g


def face3():
    F, f, g = two_sides(3)
    for h in (f, g):
        for b in range(K):
            F.add(*(x[b] for x in h.values()))
    return F


def z0():
    """the 72 simplices of the cycle z_0 (Section 4.3), labels counted from 0"""
    Z = []
    for i, s in product(range(4), (0, 1)):
        for path in permutations([j for j in range(4) if j != i]):
            p = [0] * 4
            p[i] = s
            P = [tuple(p)]
            for j in path:
                p[j] = 1
                P.append(tuple(p))
            p0, p1, p2, p3 = P
            if i:
                Z.append(((p0, 0), (p1, 0), (p2, 0), (p3, 0)))
            else:
                Z += [((p0, 1), (p0, 0), (p1, 0), (p2, 0)), ((p0, 1), (p1, 0), (p2, 0), (p3, 1)), ((p1, 0), (p2, 0), (p3, 1), (p3, 0))]
    return Z


def face4():
    F, f, g = two_sides(4)
    for b in range(K):
        odd = None
        for simplex in sorted(z0(), key=sorted):
            seen = []
            for c in range(K):
                if c != b:
                    y = F.new()                                 # y: the colour c occurs on the simplex
                    F.add(-y, *(f[v][c] for v in simplex))
                    for v in simplex:
                        F.add(y, -f[v][c])
                    seen.append(y)
            t = F.new()                                         # t: all four colours occur
            for y in seen:
                F.add(-t, y)
            F.add(t, *(-y for y in seen))
            if odd is None:
                odd = t
            else:
                u = F.new()                                     # u = odd + t modulo 2
                F.add(-u, odd, t)
                F.add(-u, -odd, -t)
                F.add(u, -odd, t)
                F.add(u, odd, -t)
                odd = u
        F.add(odd)
    return F


def h4():
    F = Formula()
    V = [(p, l) for p in product((0, 1), repeat=4) for l in range(4)]
    c = {v: F.colour() for v in V}
    opposite = lambda p: tuple(1 - x for x in p)
    adjacent = lambda v, w: near(*v, opposite(w[0]), w[1])
    for v, w in combinations(V, 2):
        if adjacent(v, w):
            for a, b in zip(c[v], c[w]):
                F.add(-a, -b)
    clique = []                                                 # its vertices have different colours: fix them
    for v in V:
        if all(adjacent(v, w) for w in clique):
            F.add(c[v][len(clique)])
            clique.append(v)
    return F


FORMULAS = {"face3": face3, "face4": face4, "h4": h4}
if __name__ == "__main__":
    sys.stdout.write(FORMULAS[sys.argv[1]]().text())
