import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from brute import *; from exact import strict_fail_all_k
from sympy import sqrt,symbols,Matrix,expand,Rational
from fractions import Fraction as Fr
# paper's polygons
for nm,P in dict(H1=[(0,0,1),(1,0,1),(1,0,0),(1,1,0),(0,1,0),(0,1,1)],H2=[(0,0,0),(0,1,0),(0,1,1),(0,0,1),(1,0,1),(1,0,0)],
  O=[(0,0,0),(0,0,1),(0,1,1),(0,1,0),(1,1,0),(1,1,1),(1,0,1),(1,0,0)],Q=[(0,0,0),(1,0,1),(1,1,0),(0,1,1)]).items():
    d,p,ms=analyse(P); print(nm,'contents',sorted(set(ms.values())),'strict-fail',strict_fail_all_k(P,d))
# author's pentagon
t,b=symbols('t b')
def pent(t,b): return [(0,0,0),(1,0,0),(1,0,t),(1,1,t),(0,b,1)]
P=pent(t,b); d=[tuple(expand(P[(i+1)%5][k]-P[i][k]) for k in range(3)) for i in range(5)]
for i,j in [(0,2),(0,3),(1,3),(1,4),(2,4)]:
    N=[expand(x) for x in cr(d[i],d[j])]; print((i,j),'u',expand(dot(N,sub(P[j],P[i]))),'gens',[expand(dot(N,x)) for x in d],
      '| sqrt2: u',expand(dot(N,sub(P[j],P[i])).subs({t:sqrt(2),b:sqrt(2)})),[expand(dot(N,x).subs({t:sqrt(2),b:sqrt(2)})) for x in d])
for T in range(2,9):
    dd,p,ms=analyse(pent(T,2)); assert max(ms.values())==2*T-1; print('t',T,ms,'strict',strict_fail_all_k(pent(T,2),dd))
_,_,ms=analyse(pent(2,2)); print('bad reals t=b=2',sorted({Fr(m,s) for m in ms.values() for s in range(1,m)}))
# referee's counterexample to the V(P,k) claim
R=[(0,0,0),(0,2,1),(0,0,2),(1,0,0),(1,1,0)]; dd,p,ms=analyse(R); print('R contents',ms,'steps',dd,'G basis',lattice_basis(dd))
# direct: crossings of L_0 with L_1+k(0,s,0), s=1,2,3 at (0,2+sk/2,1+sk/4); is it a translated vertex p_j + k Z^3 ?
ok=[]
for den in range(1,41):
  for num in range(den+1,41*den//1 if den<13 else 8*den):
    k=Fr(num,den)
    if all(any(all(((x-y)/k).denominator==1 for x,y in zip((Fr(0),2+s*k/2,1+s*k/4),q)) for q in R) for s in(1,2,3)): ok.append(k)
print('k with all three crossings in V:',ok)
