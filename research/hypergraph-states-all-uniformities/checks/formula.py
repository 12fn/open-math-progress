"""Generate exact predictions from the two closed forms in proof.md §1."""
import argparse
import csv
from fractions import Fraction
from functools import cache
import sys


class Real:
    """Rational polynomial in z = 2 cos(pi/D), reduced modulo H_(D/2)."""
    modulus = ()

    def __init__(self, coeffs):
        a = [Fraction(x) for x in coeffs]
        while a and (a[-1] == 0 or len(a) >= len(self.modulus)):
            f = a.pop()
            if f:
                shift = len(a) + 1 - len(self.modulus)
                for i, c in enumerate(self.modulus[:-1]):
                    a[shift+i] -= f*c
        self.a = tuple(a)

    @staticmethod
    def field(D):
        # Start with H_1=z and double the index by H_(2j)=H_j^2-2.
        m = [0, 1]
        while len(m)-1 < D//2:
            t = [0]*(2*len(m)-1)
            for i, a in enumerate(m):
                for j, b in enumerate(m):
                    t[i+j] += a*b
            t[0] -= 2
            m = t
        Real.modulus = tuple(m)

    def __add__(self, other):
        if not isinstance(other, Real):
            other = Real([other])
        n = max(len(self.a), len(other.a))
        s = [0]*n
        for v in (self.a, other.a):
            for i, c in enumerate(v):
                s[i] += c
        return Real(s)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Real):
            return Real(a*other for a in self.a)
        p = [0]*(len(self.a)+len(other.a))
        for i, a in enumerate(self.a):
            if a:
                for j, b in enumerate(other.a):
                    if b:
                        p[i+j] += a*b
        return Real(p)

    __rmul__ = __mul__

    def inv(self):
        # Extended Euclidean algorithm, retaining the coefficient of self.
        a, b = list(self.modulus), list(self.a)
        u, v = Real([]), Real([1])
        while b:
            q = [0]*(len(a)-len(b)+1)
            while len(a) >= len(b):
                f, i = a[-1]/b[-1], len(a)-len(b)
                q[i] = f
                for j, c in enumerate(b):
                    a[i+j] -= f*c
                while a and not a[-1]:
                    a.pop()
            a, b, u, v = b, a, v, u + Real(q)*(-1)*v
        if len(a) != 1:
            raise ZeroDivisionError()
        return u*(Fraction(1)/a[0])

    def __str__(self):
        return " ".join(map(str, self.a)) or "0"


def ids(indices):
    return " ".join(str(j) for j in indices)


def predictions(k, length=None):
    D = 1 << k.bit_length()
    h = D//2
    residues = range(2*D) if length is None else (length % (2*D),)
    Real.field(D)
    z = Real([0, 1])

    @cache
    def cosine(j):
        # cos(2t) = 2 cos(t)^2-1,  cos((2t+1)x) = 2 cos(tx) cos((t+1)x) - cos(x)
        if j == 0:
            return Real([1])
        if j == 1:
            return z*Fraction(1, 2)
        return 2*cosine(j//2)*cosine((j+1)//2) + cosine(j%2)*(-1)

    def sine(j):
        return cosine(h-j)

    def cos_sign(j):
        return (1 if j < h or j > 3*h else 0 if j == h or j == 3*h else -1)

    if k == 2:
        for n in residues:
            yield (k, D, n, "1 3", "1 3", "1 3", "1/2", 0, "", "", "")
        return

    power = k == h
    pair = k == h+1
    step = 2 if power else 1
    t = cosine(step)
    tan = sine(step)*t.inv()
    if power:
        J = [1, D-1]
        C = sine(1).inv()*Fraction(2, D)
        factor = C*(1 + (-1)*sine(1)*sine(3).inv())
    else:
        J = list(range(4)) if k == 3 else [0, h] if pair else [0]
        p = Fraction(1, 1 << (k.bit_count()-1))
        C = Real([1-p])
        factor = Real([2*p])
        for i in range(k.bit_length()):
            if k & (1 << i) == 0:
                factor = factor*cosine(1 << i)
    c2, t2, slope = C*C, t*t, factor*factor*tan*tan

    for n in residues:
        phase = (2*(n+1) if power else n-k+1) % (2*D)
        s = cos_sign(phase)
        if power:
            winners, zeros = J, []
        else:
            winners = ([0] if s > 0 else [h] if s < 0 else [0, h]) if pair else [0]
            zeros = ([0, h] if pair else [0]) if phase % D == 0 else []
            if k == 3 and not s:
                zeros += [1, 3]
        if not s:
            sign, b, lam, twoCa = 1, 1, t2, slope
        else:
            sign = -s if power else 1 if pair else s
            b, lam = 0, t
            twoCa = 2*C*factor*cosine(phase)*(sign*s)
        yield (k, D, n, ids(J), ids(winners), ids(zeros), str(c2),
               sign, b, str(lam), str(twoCa))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", help="uniformity, default 2 through 32")
    parser.add_argument("N", type=int, nargs="?", help="length representative, default all classes")
    args = parser.parse_args()
    if args.k is not None and args.k < 2:
        parser.error("uniformity must be at least 2")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("k D n centers winners zero_B C2 sign b lambda twoCa".split())
    for k in range(2, 33) if args.k is None else [args.k]:
        out.writerows(predictions(k, args.N))

