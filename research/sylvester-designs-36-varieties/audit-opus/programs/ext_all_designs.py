"""EXTENSION check: non-binary or unequally replicated designs (36 varieties, 48 blocks of 6 plots)
always lose strictly to Sylvester, for the resolvent sum at every s >= 0 (hence for A and D)."""
import sympy as sp, numpy as np, random
s=sp.symbols('s'); R=sp.Rational
Syl=R(16)/(s+39)+R(10)/(s+42)+R(9)/(s+44)
def pos(e,name):
    n,d=sp.fraction(sp.together(e)); n,d=sp.Poly(n,s),sp.Poly(d,s)
    assert n.count_roots(0,None)==0 and d.count_roots(0,None)==0 and e.subs(s,0)>0,name
    print("ok %-34s margin at s=0: %s"%(name,sp.N(e.subs(s,0),5)))
def var(T,sq,M):                       # trace T, tr L^2 >= sq, largest eigenvalue <= M
    m=R(T,35); return 35/(s+m)+(sq-R(T*T,35))/((s+m)**2*(s+M))
def big(T,M): return 1/(s+M)+R(34**2)/(34*s+T-M)   # largest eigenvalue >= M (M > T/35)
pos(R(35**2)/(35*s+1436)-Syl,"non-binary, trace <= 1436")
sq=34*40**2+2*39**2+2*(541+4*89); assert sq==59236 and 541+2*89==719
pos(var(1438,sq,60)-Syl,"trace 1438, max eig <= 60"); pos(big(1438,60)-Syl,"trace 1438, max eig > 60")
pos(var(1440,57600+25*2+1800,54)-Syl,"binary, max rep 9 (max eig <= 54)")
pos(var(1440,57600+25*6+1800,60)-Syl,"binary, max rep >= 10, eig <= 60"); pos(big(1440,60)-Syl,"binary, max eig > 60")
# numerical falsification attempt: hill-climb from Sylvester-like designs with one forced defect
import json
C=json.load(open('../../checks/certificate.json')); B0=[b for r in C['design'] for b in r]; rng=random.Random(3)
def val(B):
    N=np.zeros((36,48))
    for j,b in enumerate(B):
        for v in b:N[v,j]+=1
    w=np.linalg.eigvalsh(6*np.diag(N.sum(1))-N@N.T)[1:]
    return ((1/w).sum() if w[0]>1e-9 else 9e9), N
S0=float(Syl.subs(s,0)); best=9e9
for start in range(6):
    B=[list(b) for b in B0]; B[rng.randrange(48)][rng.randrange(6)]=rng.randrange(36)
    cur=9e9
    for it in range(6000):
        C2=[list(b) for b in B]
        if rng.random()<.5: C2[rng.randrange(48)][rng.randrange(6)]=rng.randrange(36)
        else:
            i,j,a,b=rng.randrange(48),rng.randrange(48),rng.randrange(6),rng.randrange(6); C2[i][a],C2[j][b]=C2[j][b],C2[i][a]
        v,N=val(C2)
        if N.max()<2 and (N.sum(1)==8).all(): continue
        if v<=cur: B,cur=C2,v
    best=min(best,cur)
print("Sylvester sum",S0,"best defective design found",best); assert best>S0
