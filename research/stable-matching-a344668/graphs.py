"""Produce cert/graphs.txt via two inclusion-exclusions and packed polynomials."""
from collections import Counter
from itertools import permutations, product
from math import factorial


def types(n):
    # p and q are both written in matrix (row -> column) coordinates.
    # For women this is the inverse of their pointer permutation.
    ps = list(permutations(range(n)))
    reorder = [[sum(((x >> j) & 1) << i for i,j in enumerate(p))
                for x in range(1 << n)] for p in ps]
    def term(p):
        inv = sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        support = sum(1<<i for i,a in enumerate(p) if i != a)
        return p, support, (-1)**(inv+support.bit_count())
    terms = list(map(term, ps))
    weights = Counter()
    for p, A, s in terms:
        k = A.bit_count()
        for q, B, t in terms:
            l = B.bit_count()
            if k<l or any(i!=p[i]==q[i] for i in range(n)):
                continue
            rows = [((1<<n)-1) ^ ((1<<i)|(1<<p[i])|(1<<q[i])) for i in range(n)]
            # Active rows last, active columns first.
            key = min(tuple(sorted(((A>>i&1)<<n) + tr[r] for i,r in enumerate(rows)))
                      for tr in reorder if tr[B] == (1<<l)-1)
            weights[l, key] += s*t*(1+(k>l))
    return weights


def count(n, l, rows):
    # Encode b (all marked incidences), t (special ones) at each column.
    # Positions of the mixed-radix digits are multiples of 128 bits.
    cells = [[i for i,r in enumerate(rows) if r>>j&1] for j in range(n)]
    stride, col_product = 128, 1
    pos = []
    def local(a, m, b, t):
        incoming = n - 1 - a - m
        d = 1 + a + incoming + b
        return factorial(n) // (d*(t+1)*(t+2)**(incoming*a))
    for j, neigh in enumerate(cells):
        a = int(j<l)
        m = len(neigh)
        s = a*sum(rows[i]>>n for i in neigh)
        pos.append((stride, (m+1)*stride))
        col_product *= sum(
            (-1)**(b-t)*local(a,m,b,t) << (stride*(m-b+(m+1)*(s-t)))
            for b in range(m+1) for t in range(min(s,b)+1))
        stride *= (m+1)*(s+1)
    row_product = 1
    for r in rows:
        a = r>>n
        js = [j for j in range(n) if r>>j&1]
        factor = 0
        for choices in product(*(range(2+int(a and j<l)) for j in js)):
            exponent = sum(pos[j][0]+(x==2)*pos[j][1] for j,x in zip(js,choices) if x)
            factor += local(a,len(js),len(js)-choices.count(0),choices.count(2)) << exponent
        row_product *= factor
    return ((row_product*col_product + ((1 << (stride-128)) // 2)) >> (stride-128)) % (1<<128)


if __name__ == "__main__":
    for n in range(1,6):
        for (l,rows), mult in sorted(types(n).items()):
            print(n, l, *rows, mult, count(n,l,rows))
