"""The small example of the README, from the definitions."""
from fractions import Fraction
from itertools import combinations


def exponent(w):
    """Largest exponent of a factor of w, and a factor that attains it."""
    best = (Fraction(0), '')
    for i in range(len(w)):
        for j in range(i + 1, len(w) + 1):
            f = w[i:j]
            p = next(p for p in range(1, len(f) + 1) if f[p:] == f[:-p])
            best = max(best, (Fraction(len(f), p), f))
    return best


def insert(w, marks):
    for g, a in sorted(marks, reverse=True):
        w = w[:g] + a + w[g:]
    return w


def need(ok):
    if not ok:
        raise SystemExit('CHECK FAILED')


cap = Fraction(7, 3)
word, marks = '010110', [(1, '1'), (3, '0'), (5, '0')]
seen = set()
for r in range(4):
    for A in combinations(marks, r):
        v = insert(word, A)
        e, f = exponent(v)
        need(e <= cap)
        seen.add(v)
        print('insert at gaps %-10s %-10s largest exponent %s, for example %s' % ([g for g, _ in A], v, e, f))
need(len(seen) == 8)
print('all 8 choices are allowed and give 8 different words')
for A in ([(1, '1')], [(2, '1')], [(1, '1'), (2, '1')]):
    v = insert(word, A)
    print('insert 1 at gaps %-7s %-9s largest exponent %s' % ([g for g, _ in A], v, exponent(v)[0]))
need(exponent(insert(word, [(1, '1'), (2, '1')]))[0] == 3)
