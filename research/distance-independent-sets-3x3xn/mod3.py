"""Check the incidental mod 3 pattern. Work in F3[X]/(X^4+2X^3+X^2+X+2).
A tuple of length four stores coefficients in ascending order."""
import sys,json
from pathlib import Path
from itertools import permutations
def plus(a,b):
    return tuple((x+y)%3 for x,y in zip(a,b))
def times(a,b):
    c=[0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    for i in range(6,3,-1):
        for j,t in enumerate([2,1,1,2]):
            c[i-4+j]-=t*c[i]
    return tuple(z%3 for z in c[:4])
zero=(0,0,0,0)
one=(1,0,0,0)
x=(0,1,0,0)
def neg(a):return plus(a,a)
def det(M):
    value=zero
    for perm in permutations(range(len(M))):
        term=one
        for i,j in enumerate(perm):
            term=times(term,M[i][j])
            for k in perm[:i]:
                if k>j:term=neg(term)
        value=plus(value,term)
    return value

def verify(path):
    # Orbit-sum entries by direct distance, W=I mod 3.
    sites=[(i,j) for i in range(3) for j in range(3)]
    A=[]
    powers=[one]
    for _ in range(85):powers.append(times(powers[-1],x))
    for s,t in [(0,0),(0,1),(1,1)]:
        row=[zero]*3
        for i,j in sites:
            k=(i==1)+(j==1)
            row[k]=plus(row[k],powers[4-abs(i-s)-abs(j-t)])
        A.append(row)
    roots=[]
    for m in range(4,84):
        z=powers[m]
        factor=times(z,plus(z,neg(one)))
        M=[[plus(times(factor,A[i][j]),plus(one,neg(x)) if i==j else zero)
            for j in range(3)] for i in range(3)]
        w=[plus(one,neg(powers[m+k])) for k in range(3)]
        if det(M)==zero and det([r+[u] for r,u in zip(M,w)]+[w+[zero]])==zero:
            roots.append(m)
    if json.loads(Path(path).read_text())!=roots:
        raise ValueError('modular class mismatch')
    print('mod 3 common roots for m mod 80:',roots)
if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'cert/mod3.json')
