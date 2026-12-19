# Independent check of the arithmetic inequalities Q (j=1) and Q1,Q2,Q3 (j>=2) in proof.md,
# re-derived from the proof's definitions. Tiny polynomial algebra over Fractions in x,y,z.
from fractions import Fraction as Fr
from itertools import product
from math import comb
class Pl:
    def __init__(s,d=None): s.d={k:v for k,v in (d or {}).items() if v!=0}
    @staticmethod
    def c(v): return Pl({(0,0,0):Fr(v)})
    def __add__(a,b):
        b=b if isinstance(b,Pl) else Pl.c(b); d=dict(a.d)
        for k,v in b.d.items(): d[k]=d.get(k,0)+v
        return Pl(d)
    __radd__=__add__
    def __neg__(a): return Pl({k:-v for k,v in a.d.items()})
    def __sub__(a,b): return a+(-(b if isinstance(b,Pl) else Pl.c(b)))
    def __rsub__(a,b): return Pl.c(b)-a
    def __mul__(a,b):
        b=b if isinstance(b,Pl) else Pl.c(b); d={}
        for k1,v1 in a.d.items():
            for k2,v2 in b.d.items():
                k=tuple(p+q for p,q in zip(k1,k2)); d[k]=d.get(k,0)+v1*v2
        return Pl(d)
    __rmul__=__mul__
X=Pl({(1,0,0):Fr(1)}); Yv=Pl({(0,1,0):Fr(1)}); Z=Pl({(0,0,1):Fr(1)})
def C2(t): return t*(t-1)*Fr(1,2)
def quantities(s,j,m):
    l=s+j; k=l+m; C=C2(l); A=k+C; D=C+m; N=k*A+C+D
    Xs=A+k*s; H=Xs-1
    # B = sum_{i=l}^{l+s-1} i + m*l = s*l + C2(s+1)-s... compute: sum_{i=0}^{s-1}(l+i)=s*l+C2(s)
    B=s*l+C2(s)+m*l
    L=N-2*H+1; V=L-B+C2(j); h=j-1
    return dict(l=l,k=k,C=C,A=A,D=D,N=N,H=H,B=B,L=L,V=V,h=h)
def Qs(s,j,m):
    q=quantities(s,j,m); l,k,C,N,H,B,L,V,h=[q[t] for t in 'l k C N H B L V h'.split()]
    Q=2*(N-2*H-B-2*l-1)
    Q1=2*V-j*(2*(1+l+s)+4*(h+l-2)+5+h)
    Q2=2*(L-2*k*l-C)
    Q3=2*((k-j)*V-j*(k*j+C-C2(j)+B))
    return Q,Q1,Q2,Q3
def minneg(p): return [ (k,v) for k,v in p.d.items() if v<0]
origins=[(1,6,1),(2,5,1),(3,4,1),(4,3,1),(5,2,1),(1,3,4),(2,2,4)]
for s0,j0,m0 in origins:
    Q,Q1,Q2,Q3=Qs(s0+X,j0+Yv,m0+Z)
    print('origin',(s0,j0,m0),'neg coeffs Q1,Q2,Q3:',minneg(Q1),minneg(Q2),minneg(Q3),
          'const/x/y:',[ (P.d.get((0,0,0),0),P.d.get((1,0,0),0),P.d.get((0,1,0),0)) for P in (Q1,Q2,Q3)])
for s0,m0 in [(6,1),(2,4)]:
    Q=Qs(s0+X,1,m0+Z)[0]
    print('j=1 origin',(s0,m0),'neg coeffs Q:',minneg(Q),'const/x:',Q.d.get((0,0,0),0),Q.d.get((1,0,0),0))
# brute numeric scan as a second check, over the claimed domain
bad=[]
for l in range(3,80):
    for s in range(1,l):
        j=l-s
        for m in range(1,60):
            if not (l>=7 or m>=4): continue
            Q,Q1,Q2,Q3=Qs(s,j,m)
            if j==1:
                if Q<0: bad.append(('Q',l,s,m,Q))
            elif l>=4:
                for nm,v in (('Q1',Q1),('Q2',Q2),('Q3',Q3)):
                    if v<0: bad.append((nm,l,s,m,v))
            else:  # l=3, s=1, j=2
                q=quantities(s,j,m); Y1=j*(q['A']+q['k']*s)+comb(s+1,2)+m+comb(j,2)
                if q['N']-2*q['H']-Y1!=(q['k']-6)*(q['k']+1): bad.append(('l3id',m))
                if q['N']-2*q['H']-Y1<0: bad.append(('l3',m))
print('numeric violations:',bad[:10],len(bad))
# How tight: smallest Q values over domain (to see near-misses)
