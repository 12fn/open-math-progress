"""Independent check of the integer witnesses, plus all 45 table entries.
For a line (S,x,y): chamber = signs of (x_i, i in S\\{1}; L_j = sum_i K_ij x_i, j in T) at x_1=1.
Identity: sum_{i in S} u_i X_i + sum_{j in T} y_j L_j(X) = 0 for all X, where u = -K_{S,T} y.
If sign(u_i)=sign(x_i) and sign(y_j)=sign(L_j), then on the closed chamber |u_i||X_i| <= -u_1, so it is bounded."""
from math import comb
from collections import Counter
from fractions import Fraction
import pathlib
D=pathlib.Path(__file__).resolve().parent.parent
sg=lambda t:(t>0)-(t<0)
def run(n,r):
    seen=set(); size=Counter(); perS=Counter()
    for ln in open(D/f"witnesses-{n}-{r}.txt"):
        v=[int(t) for t in ln.split()]; m=v[0]; S=[i for i in range(1,n+1) if m>>(i-1)&1]; T=[i for i in range(1,n+1) if i not in S]
        assert 1 in S and T and len(v)==n+1 and m<2**n
        x=v[1:1+len(S)]; y=v[1+len(S):]
        K=[[sum(i**k*j**k for k in range(r)) for j in T] for i in S]
        X=[Fraction(t,x[0]) for t in x]; assert x[0]>0
        L=[sum(K[a][b]*X[a] for a in range(len(S))) for b in range(len(T))]
        u=[-sum(K[a][b]*y[b] for b in range(len(T))) for a in range(len(S))]
        assert all(X) and all(L) and all(y) and u[0]<0
        assert all(sg(a)==sg(b) for a,b in zip(X[1:],u[1:])) and all(sg(a)==sg(b) for a,b in zip(L,y))
        assert sum(a*b for a,b in zip(u,X))+sum(a*b for a,b in zip(y,L))==0
        assert all(abs(u[i])*abs(X[i])<=-u[0] for i in range(len(S)))
        key=(m,)+tuple(map(sg,X[1:]))+tuple(map(sg,L)); assert key not in seen; seen.add(key); size[len(S)]+=1; perS[m]+=1
    assert all(c==sum(comb(bin(m).count('1')-1,j)*comb(n-bin(m).count('1')-1,j) for j in range(r)) for m,c in perS.items())
    return len(seen),dict(sorted(size.items())),len(perS)
for n,r in((8,2),(9,3)):
    c,s,k=run(n,r); print(n,r,"chambers with 1 in S:",c,"doubled:",2*c,s,"splits",k,"of",2**(n-1)-1)
def Cn(n,r): return sum(comb(n,p)*comb(p-1,j)*comb(n-p-1,j) for p in range(1,n) for j in range(r))
# Table 2 is not copied. SHA-256 of its rows "n c1 c2 c3 c4 c5", one per line.
TAB="8ccc4da2629c5657cea2eec0ff5b271b34f1a6484e708eee9785206235e2a90f"
from hashlib import sha256
def digest(change): return sha256("".join(" ".join(str(change.get((n,r),Cn(n,r)) if r else n) for r in range(6))+"\n" for n in range(2,11)).encode()).hexdigest()
assert digest({})!=TAB and digest({(8,2):2056,(9,3):11860})==TAB
for n,r,t in((8,2,2056),(9,3,11860)): print("table differs",n,r,t,Cn(n,r))
B=lambda n:comb(2*n-2,n-1)
for r in range(1,40):
    assert all(Cn(n,r)==B(n) for n in range(2,2*r+2))
    assert B(2*r+2)-Cn(2*r+2,r)==comb(2*r+2,r+1)
    assert B(2*r+3)-Cn(2*r+3,r)==2*(r+1)*comb(2*r+3,r+1)
    assert B(2*r+4)-Cn(2*r+4,r)==2*comb(r+2,2)*comb(2*r+4,r+1)+((r+1)**2+1)*comb(2*r+4,r+2)
print("deficits ok to r=39")
from math import factorial
for r in(1,2,3,4):
    for n in(100,1000,4000): print("ratio r",r,"n",n,float(Fraction(Cn(n,r)*4**(r-1)*factorial(r-1)**2,2**n*n**(2*r-2)))if n<1100 or r<3 else "")
print([Cn(n,2) for n in range(2,12)],[Cn(n,3) for n in range(2,12)])
