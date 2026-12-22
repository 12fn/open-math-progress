"""AUDIT: tests of the divisibility theorem.
(1) 2-adic strengthening that contains it: odd order, symmetric integral, EVEN diagonal, e = largest 2-exponent in the
    Smith form; if 2^e*A^-1 has even diagonal at 2 then 2^5 | det. Random matrices hit this hypothesis often.
(2) genuine hollow/hollow-inverse integral matrices: random walks of congruences I+tE_ij (A_ij=B_ij=0) with integer scalings.
(3) controls: hypothesis dropped -> 32 fails; even order -> 32 fails."""
import random
from fractions import Fraction as F
from seeds import inverse,load,adj,D
def v2(x):
    x=F(x)
    if x==0:return 10**9
    a,b=x.numerator,x.denominator;k=0
    while a%2==0:a//=2;k+=1
    while b%2==0:b//=2;k-=1
    return k
random.seed(5)
hit=0;mn=99;drop=0;tot=0
for n in(3,5,7,9):
    h=0
    for _ in range(12000 if n<9 else 5000):
        w=random.choice([1,2,4]);A=[[0]*n for _ in range(n)]
        for i in range(n):
            A[i][i]=2*random.randint(-2,2)
            for j in range(i):A[i][j]=A[j][i]=random.randint(-w,w)*random.choice([1,1,2])
        d,B=inverse(A)
        if d==0:continue
        tot+=1;e=-min(v2(x) for r in B for x in r)
        if all(v2(B[i][i])>-e for i in range(n)):
            h+=1;assert v2(d)>=5,(A,d);mn=min(mn,v2(d))
        else:drop+=v2(d)<5
    print('order',n,'hypothesis hits',h);hit+=h
print('total',tot,'hits',hit,'min v2(det) under hypothesis',mn,'| v2<5 when hypothesis fails:',drop)
# exact hollow walks
for name in('odd49.edges',):
    A=adj(load(D/'cert'/name));d,B=inverse(A);n=len(A);A=[r[:] for r in A];steps=0
    for _ in range(4000):
        i,j=random.sample(range(n),2)
        if A[i][j]==0==B[i][j]:
            t=random.randint(-2,2)
            # S=I+t E_ij : col j += t col i ; inverse gets i -= t j
            for k in range(n):A[k][j]+=t*A[k][i]
            for k in range(n):A[j][k]+=t*A[i][k]
            for k in range(n):B[k][i]-=t*B[k][j]
            for k in range(n):B[i][k]-=t*B[j][k]
            steps+=1
        if steps==150:break
    c=[random.choice([1,1,1,2,3,-1]) for _ in range(n)];A=[[c[i]*c[j]*A[i][j] for j in range(n)] for i in range(n)]
    d2,B2=inverse(A);assert all(A[i][i]==0==B2[i][i] for i in range(n));print(name,'walk steps',steps,'det',d2,'mod 32',d2%32,'max entry',max(abs(x) for r in A for x in r))
print('even-order control: K2 det',inverse([[0,1],[1,0]])[0])
