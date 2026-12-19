"""Test submitted arithmetic routines on small instances with direct answers."""
import sys
sys.path.insert(0,'..')
from random import Random
from check_four import incompatible
from check_five import common_formulas
from check_powers import possible_common,ten_common

rng=Random(170021)
passed=0
for _ in range(10000):
    m=rng.randrange(1,34)
    x=rng.randrange(m)
    limit=rng.randrange(300)
    def option():
        p=rng.randrange(1,61)
        return p,rng.randrange(p)
    clauses=[[option() for _ in range(rng.randrange(8))] for _ in range(rng.randrange(7))]
    brute=any(all(any(t%p==r for p,r in group) for group in clauses)
              for t in range(x,limit,m))
    passed+=brute
    assert incompatible(clauses,x,m,limit)==(not brute)
print('10000 direct comparisons with starting class and exclusive bound, feasible',passed)

for e in range(5,11):
    a=1<<(e-2)
    U=1<<[0,35,36,37,38,44,45][e-4]
    # The two lines meet at 2*U, after their order at U changes.
    l=[{(5*a*a,4*a+2*U//(a*a),0)},{(5*a*a+1,4*a,0)}]
    try:
        if e==10:list(ten_common(l,[[],[]]))
        else:common_formulas(l,a*a,U)
    except ValueError as err:assert str(err)=='unseparated affine formulas'
    else:raise AssertionError(e)
    if e>=8:
        bands=[[(5,6)],[(4,5)],[(5,5)]]
        try:
            if e==10:list(ten_common([set()]*3,bands))
            else:possible_common([set()]*3,bands,a*a,U)
        except ValueError as err:assert str(err)=='overlapping error intervals'
        else:raise AssertionError(e)
print('crossings at twice the minimum U rejected at e=5..10, singleton intersections rejected at e=8..10')
