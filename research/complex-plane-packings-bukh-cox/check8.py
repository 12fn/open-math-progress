"""Verify the eight explicit Pluecker vectors, in the ring of the paper.
Only the Python standard library. No use of numerical approximations."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys

# A polynomial is a map from sorted words to integer coefficients.
def add(*args):
    h = Counter()
    for a in args:
        h.update(a)
    return {k:v for k,v in h.items() if v}

def scale(n,a):
    return {k:n*v for k,v in a.items() if n*v}

rules = {
    "ii":{"":-1}, "ss":{"":3}, "uu":{"":2,"s":2},
    "aa":{"":1,"s":1}, "bb":{"":-1,"s":1},
    "pq":{"ab":1}, "pp":{"":1,"s":1,"u":1}, "qq":{"":1,"s":1,"u":-1}
}

def reduce_term(word,n):
    word = ''.join(sorted(word))
    for key,rep in rules.items():
        if all(word.count(k)>=key.count(k) for k in key):
            rest = word.replace(key[0],'',1).replace(key[1],'',1)
            return add(*(reduce_term(rest+u,n*v) for u,v in rep.items()))
    return {word:n}

def mul(a,b):
    return add(*(reduce_term(k+l,r*s) for k,r in a.items() for l,s in b.items()))

def conj(a):
    return {w:v*(-1)**w.count("i") for w,v in a.items()}

def entry(s):
    if s == '0':
        return {}
    sign = -1 if s.startswith('-') else 1
    key = s.removeprefix('-')
    if key not in [u+v for u in ('','i') for v in 'abpq']:
        raise ValueError('bad letter')
    return reduce_term(key,sign)

def check(path):
    V = [list(map(entry,line.split())) for line in Path(path).read_text().splitlines()]
    if len(V)!=8 or any(len(v)!=6 for v in V):
        raise ValueError('shape')
    for j,(a,b,c,d,e,f) in enumerate(V):
        if not a or add(mul(a,f),scale(-1,mul(b,e)),mul(c,d)):
            raise ValueError(f'Pluecker {j}')
    for j,k in combinations_with_replacement(range(8),2):
        h = add(*(mul(conj(a),b) for a,b in zip(V[j],V[k])))
        if (j==k and h!={"":2,"s":4}) or (j!=k and mul(h,conj(h))!={"":4}):
            raise ValueError(f'Gram {j},{k}')
    print("eight OK: all 8 pivots, quadrics, norms and 28 squared overlaps")

if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else 'eight.txt')
