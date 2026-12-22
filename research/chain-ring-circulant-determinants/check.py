"""Finite rings as pairs a+bX, X^2=u+vX. Direct Leibniz determinants."""
from itertools import product,permutations
from collections import Counter
from math import gcd

def run(name,m,h,u,v,gamma,p,orders):
    # h=1 for the constant ring, h=m otherwise
    N=m*h
    def mul(i,j):
        a,b=i%m,i//m
        c,d=j%m,j//m
        return (a*c+u*b*d)%m+m*((a*d+b*c+v*b*d)%h)
    R=range(N)
    table=[[mul(i,j) for j in R] for i in R]
    units=[i for i in R if 1 in table[i]]
    ideals={frozenset(row) for row in table}
    assert all(x<=y or y<=x for x in ideals for y in ideals)
    assert set(table[gamma])==set(R)-set(units)
    powers=[1]
    while powers[-1]:powers.append(mul(powers[-1],gamma))
    for n in orders:
        terms=Counter()
        for s in permutations(range(n)):
            sign=(-1)**sum(s[i]>s[j] for j in range(n) for i in range(j))
            terms[tuple(sorted((s[i]-i)%n for i in range(n)))]+=sign
        def det(row):
            a=b=0
            for indices,coeff in terms.items():
                t=1
                for i in indices:t=table[t][row[i]]
                a+=coeff*(t%m)
                b+=coeff*(t//m)
            return a%m+m*(b%h)
        C=Counter(map(det,product(R,repeat=n)))
        c52=all(C[x]==C[table[x][y]] for x in powers for y in units)
        c53=all(C[x] for x in units)
        predicted=n%p!=0 or set(table[p%m])==set(table[gamma])
        assert c52==c53==predicted
        if name=='dual2' and n==2:assert [C[x] for x in R]==[8,8,0,0]
        print(name,n,N**n,c52,c53,'unit image',sum(C[x]>0 for x in units),'/',len(units))
run('Z4',4,1,0,0,2,2,[1,2,3,4,6])
run('Z9',9,1,0,0,3,3,[3])
run('dual2',2,2,0,0,2,2,[1,2,3,4,6])
run('dual3',3,3,0,0,3,3,[2,3])
run('F4',2,2,-1,-1,0,2,[2,4,6])
run('GR4,2',4,4,-1,-1,2,2,[2,4])
run('GR8,2',8,8,-1,-1,2,2,[2])
run('ramified4',4,4,2,0,4,2,[2,3,4])
