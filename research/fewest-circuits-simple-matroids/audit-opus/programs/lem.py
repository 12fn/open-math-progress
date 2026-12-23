import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
# independent checks of the integer lemmas and of Prop 11's inequalities, brute force
from math import comb
from itertools import combinations_with_replacement as cwr, combinations
from fractions import Fraction as Fr
def Cp(z,j): return comb(z,j) if z>=0 else 0
bad=0;n1=n2=0
def parts(tot,l,lo=1):
    if l==1:
        if tot>=lo: yield (tot,)
        return
    for a in range(lo,tot//l+1):
        for r in parts(tot-a,l-1,a): yield (a,)+r
for q in range(1,11):
    N=q+1;K=comb(N,3);phi=lambda a:Cp(N-a,3)
    for a in range(N+4):
        for b in range(N+4):
            for c in range(N+4):
                if phi(a)+phi(b)+phi(c)+a*b*c<K+phi(a+b)+phi(b+c): bad+=1
    for x in range(1,N+4):
        D={}
        for Y in range(1,16):
            for l in range(1,min(Y,8)+1):
                for y in parts(Y,l):
                    e2=sum(u*v for u,v in combinations(y,2)); e3=sum(u*v*w for u,v,w in combinations(y,3))
                    d=(l-1)*K+phi(Y)-sum(map(phi,y))-x*e2-e3; n1+=1
                    if d>phi(x) or d>(N-x-2)*e2: bad+=1
                    if l>1 and d>0: D[e2]=max(D.get(e2,-9**9),d)
        # Lemma 2: keep the Pareto front (smallest e2, largest d), multisets up to 6 groups
        fr=[];m=0
        for e in sorted(D):
            if D[e]>m: m=D[e]; fr.append((e,m))
        for s in range(1,7 if len(fr)<9 else 5):
            for t in cwr(fr,s):
                n2+=1
                if sum(d for _,d in t)>phi(x)+sum(a[0]*b[0] for a,b in combinations(t,2)): bad+=1
print('Lemma 1/2: tests',n1,n2,'violations',bad)
assert bad==0 and (n1,n2)==(57760,190590)
# Prop 11: exact maximum of Lambda by dynamic search over multisets of b_j obeying delta<=q-2 (Lemma 8 lower bound), om=(g+1)E (or C(k,2) if b=2,k>=4,since a 3-point line is excluded)
bad=0;ct=0;slack={}
for k in range(3,12):
    g=comb(k-1,2)
    for q in range(g+4,g+70):
        K=comb(q+1,3);T=comb(q,3)-q+2;R=comb(k,3)-k*comb(q,2)+2*K-T
        psi=lambda b:K-Cp(q+1-b,3)
        opt=[]
        for b in range(2,3*q):
            E=comb(b,2)
            if min(1+g+E,1+(b-1)*(g+1))<=q-2:
                om=(g+1)*E if (b>2 or k==3) else comb(k,2)
                lam=b*psi(1)-psi(b)-om
                if lam>0: opt.append((E,lam))
        # maximise sum lam - sum_{i<j}E_iE_j : depends on (sumE); DP over sum E: value(sumE); adding E costs E*sumE
        best={0:0};top=0;fr=dict(best)
        while fr:
            nx={}
            for s,v in fr.items():
                for E,l in opt:
                    if l-E*s>0 and s+E<4*q*q:
                        w=v+l-E*s
                        if w>best.get(s+E,-1) : best[s+E]=w;nx[s+E]=w
            fr=nx
        top=max(best.values());ct+=1
        if top>=R: bad+=1;print('FAIL',k,q,top,R)
        slack.setdefault(k,[]).append((R-top,q))
print('Prop 11 cases',ct,'fail',bad,'least slack per k',{k:min(v) for k,v in slack.items()})
assert bad==0 and ct==594 and min(slack[3])==(1,5)
