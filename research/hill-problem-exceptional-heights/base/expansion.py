"""Exact coefficient checks for proof.md §§3-5. Python standard library."""
from fractions import Fraction as Q
from math import comb


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# Polynomials in cos(phi),sin(phi) with rational coefficients.
class Trig(dict):
    def __add__(self, other):
        p = Trig(self)
        for key, value in other.items():
            p[key] = p.get(key, Q(0)) + value
        return p

    def __neg__(self):
        return Trig({key: -v for key, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        p = Trig()
        for (i, j), u in self.items():
            for (k, l), v in other.items():
                key = (i+k, j+l)
                p[key] = p.get(key, Q(0)) + u*v
        return p

    def mean(self):
        # Mean over [0,pi]. For even j expand sin^j=(1-cos^2)^(j/2).
        # Odd i integrates to zero. No even i with odd j is needed.
        result = Q(0)
        for (i, j), v in self.items():
            if not v or i % 2:
                continue
            require(j % 2 == 0, 'mean parity')
            for k in range(j//2+1):
                m = i//2+k
                result += v*(-1)**k*comb(j//2, k)*Q(comb(2*m, m), 4**m)
        return result


def product(a, b):
    return [[sum((x*y for x, y in zip(row, col, strict=True)), row[0]-row[0])
             for col in zip(*b, strict=True)] for row in a]


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def conj(a, b):
    return product(product(transpose(a), b), a)


def mean(a):
    return [[x.mean() for x in row] for row in a]


def coefficients():
    z, o = Trig(), Trig({(0, 0): Q(1)})
    c, s = Trig({(1, 0): Q(1)}), Trig({(0, 1): Q(1)})
    c2, c4 = c*c, c*c*c*c
    f = Trig({(0, 0): Q(1, 2)})*(c2+c4)
    twice = c2+c2
    # Coefficients before passing to rotating oscillator coordinates.
    first = [[z, twice, z, z], [-twice, z, z, z],
             [z, z, z, twice], [z, z, -twice, z]]
    real = o + Trig({(0, 0): Q(9)})*c4
    imag = o - Trig({(0, 0): Q(3)})*c4
    second = [[z, z, -f, z], [z, z, z, -f],
              [real+f, z, z, z], [z, imag+f, z, z]]
    osc = [[c, z, s, z], [z, c, z, s],
           [-s, z, c, z], [z, -s, z, c]]
    a, b = mean(conj(osc, first)), mean(conj(osc, second))
    require(a == [[0, 1, 0, 0], [-1, 0, 0, 0],
                  [0, 0, 0, 1], [0, 0, -1, 0]], 'linear')
    require([[8*x for x in row] for row in b] ==
            [[0, 0, -12, 0], [0, 0, 0, -6],
             [30, 0, 0, 0], [0, 0, 0, 0]], 'quadratic')
    print('PASS linear and quadratic averages')
    ab, ba = product(a, b), product(b, a)
    # Coefficient of epsilon^3 in S_M, divided by pi^2.
    m = [[(x+y)/2 for x, y in zip(r, t)] for r, t in zip(ab, ba)]
    half = [[0, 0, 1, 0], [0, 0, 0, 1],
            [-1, 0, 0, 0], [0, -1, 0, 0]]
    n = conj(transpose(half), m)
    for name, matrix, p, q in [('P', m, 9, 15), ('C', n, 15, 9)]:
        for i, sign in [(0, -1), (1, 1)]:
            j = 3-i
            block = [[8*matrix[k][l] for l in (i, j)] for k in (i, j)]
            require(block == [[0, sign*p], [sign*q, 0]], name)
            require(block[0][1]*block[1][0] == 135, 'split')
            print('PASS', name, (i, j), 'cubic block x 8/pi^2',
                  [[int(x) for x in row] for row in block])


if __name__ == '__main__':
    coefficients()
