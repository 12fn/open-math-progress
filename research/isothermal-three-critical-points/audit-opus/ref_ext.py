# (a) exact Bernstein proof that disc<0 for 1/20<=s<=1/3 (and s<1 if possible), 0<L<=27  => exactly one exterior root
# (b) conversion-free conflicts with the paper's printed numbers and Figs. 5, 6
import sympy as sp, sys, numpy as np
from fractions import Fraction as Q
from math import comb
from scipy.optimize import brentq
sys.path.insert(0,sys.path[0]); from ref_count import sturm,quart
s,L=sp.symbols('s L')
def poly(k):
    A,B,C,D,E=quart(k,s,L); I=12*A*E-3*B*D+C**2;J=72*A*C*E+9*B*C*D-27*A*D**2-27*B**2*E-2*C**3
    return sp.Poly(sp.expand(sp.cancel((4*I**3-J**2)/(27*L**2))),s,L)
def bern(p,s0,s1,l0,l1):
    q=sp.Poly(sp.expand(p.as_expr().subs({s:s0+(s1-s0)*s,L:l0+(l1-l0)*L},simultaneous=True)),s,L)
    n,m=q.degree(s),q.degree(L); c={(i,j):v for (i,j),v in q.terms()}
    M=[[Q(int(sp.numer(c.get((i,j),0))),int(sp.denom(c.get((i,j),0)))) for j in range(m+1)] for i in range(n+1)]
    return [[sum(Q(comb(i,a)*comb(j,b),comb(n,a)*comb(m,b))*M[a][b] for a in range(i+1) for b in range(j+1)) for j in range(m+1)] for i in range(n+1)]
def split1(v):
    l=[v[0]];r=[v[-1]];w=v
    while len(w)>1:
        w=[(x+y)/2 for x,y in zip(w,w[1:])]; l.append(w[0]); r.append(w[-1])
    return l,r[::-1]
def neg(B,depth=0,mx=16):
    if all(x<=0 for row in B for x in row) and B[0][0]<0 and B[-1][0]<0 and B[0][-1]<0 and B[-1][-1]<0: return 1
    if depth>=mx: return None
    if any(B[i][j]>0 for i in (0,-1) for j in (0,-1)): return None
    if depth%2==0:
        c=[split1([B[i][j] for i in range(len(B))]) for j in range(len(B[0]))]
        B1=[[c[j][0][i] for j in range(len(c))] for i in range(len(B))];B2=[[c[j][1][i] for j in range(len(c))] for i in range(len(B))]
    else:
        c=[split1(row) for row in B]; B1=[x[0] for x in c];B2=[x[1] for x in c]
    a=neg(B1,depth+1,mx)
    if a is None: return None
    b=neg(B2,depth+1,mx); return None if b is None else a+b
R=sp.Rational
for k in (1,2):
    p=poly(k)
    boxes=neg(bern(p,R(1,20),R(1,3),0,27))
    assert boxes == {1:9,2:5}[k]
    print('k',k,'Q<0 on [1/20,1/3]x[0,27]: boxes',boxes)
    print('   optional search beyond theorem, [1/3,1]x[0,27], certificate:',neg(bern(p,R(1,3),1,0,27)))
from ref_fig import folds
lo=lambda k,S: [q[1]**.5 for q in folds(k,S) if q[1]>0][0]
up=lambda k,S: [q[1]**.5 for q in folds(k,S) if q[1]>0][1]
tip={1:.03433777335,2:.01754858856}
for k,(a,b) in {1:(3.48,3.63),2:(3.50,3.67)}.items():
    inv=lambda f,v: brentq(lambda S:f(k,S)-v,1e-3,tip[k]*(1-1e-7))
    S1,S0,Sm=inv(up,b-.005),inv(up,b+.005),inv(up,b)
    print('k',k,'upper=',b,'+-.005 -> s in [%.6f,%.6f], lower edge in [%.4f,%.4f], central %.4f; paper prints'%(S0,S1,lo(k,S1),lo(k,S0),lo(k,Sm)),a)
    print('   lower=%.2f -> s=%.6f upper=%.4f'%(a,inv(lo,a),up(k,inv(lo,a))))
    print('   upper fold at lambda=4: s=%.8f'%inv(up,4.0),' at 3.8: %.6f'%inv(up,3.8))
    lam={1:3.37,2:3.385}[k]
    print('   lambda',lam,'three roots for s in (%.7f,%.7f)'%(inv(lo,lam),inv(up,lam)))
def ex(k,S,lam): return sturm(quart(k,Q(S),Q(lam)**2),Q(2),None)
for k,S,lam in ((1,'333/10000','337/100'),(2,'1725/100000','677/200'),(1,'257/10000','347/100'),(2,'1285/100000','349/100')):
    c=[float(x) for x in quart(k,Q(S),Q(lam)**2)]
    print('exact count',k,S,lam,ex(k,S,lam),[round(float(z.real),4) for z in np.roots(c)])
