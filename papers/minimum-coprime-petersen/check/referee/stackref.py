# stacked prisms C_w x P_h
import sys
from math import gcd
def pf(x):
    x=abs(x); s=set(); p=2
    while p*p<=x:
        while x%p==0: s.add(p); x//=p
        p+=1
    if x>1: s.add(x)
    return s
for name,w,L in (('seven',7,1155),('nine',9,231),('eleven',11,715)):
    D=w+1; R=[list(map(int,l.split())) for l in open(f'../{name}.txt') if l.strip()]
    assert len(R)==L+(1 if w==9 else 0) and all(len(r)==w+1 and r[0] in(1,-1) for r in R)
    base=pf(D*L); exitrow=R[L] if w==9 else None
    row=lambda t,last: exitrow if (exitrow and last and t%L==114) else R[t%L]
    # periodic proof
    A=[[D*t+a for a in R[t][1:]] for t in range(L)]
    allv=[x for r in A for x in r]; assert len(set(allv))==w*L and min(allv)>=1 and max(allv)<=D*L
    over=[(t,max(A[t])-(D*(t+1)-1)) for t in range(L) if max(A[t])>D*(t+1)-1]; print(name,'overshoots',over)
    # running maximum for a stack ending at t (first period)
    m=0; bad=[]
    for t in range(L):
        m=max(m,max(A[t])); 
        if m>D*(t+1)-1: bad.append(t)
    print('  heights where the running max is too big: phases',bad)
    neg=[(t,min(A[t])) for t in range(L) if min(A[t])<=D*t-D]; print('  rows reaching below previous layer block:',len(neg))
    def cyc(r): 
        for j in range(w): a,b=r[j],r[(j+1)%w]; assert a!=b and gcd(a,b)==1 and pf(a-b)<=base
    def ver(p,q,rot):
        for j in range(w): a,b=q[j],p[(j+rot)%w]; assert a!=b and gcd(a,b)==1 and pf(a-b)<=base,(name,a,b)
    for t in range(L): cyc(A[t])
    for t in range(1,L): ver(A[t-1],A[t],R[t][0])
    ver(A[-1],[x+D*L for x in A[0]],R[0][0])
    if exitrow:
        e=[D*114+a for a in exitrow[1:]]; cyc(e); ver(A[113],e,exitrow[0]); assert max(e)<=D*115-1 and len(set(e))==w and min(e)>=1
        assert not set(e)&{x for t in range(114) for x in A[t]}
        print('  phase114',A[114],'phase115',A[115],'exit',e)
    # direct whole graphs, physical coordinates, all heights, incrementally
    def direct(h):
        G=[];c=0
        for t in range(h):
            r=row(t,t==h-1); c+=r[0]; lay=[0]*w
            for j in range(w): lay[(j+c)%w]=D*t+r[1+j]
            G.append(lay)
        f=[x for l in G for x in l]; assert len(set(f))==w*h and min(f)>=1 and max(f)==D*h-1,(w,h,max(f))
        for t in range(h):
            for j in range(w):
                assert gcd(G[t][j],G[t][(j+1)%w])==1
                if t: assert gcd(G[t][j],G[t-1][j])==1
    for h in list(range(1,400))+list(range(L-3,L+4))+list(range(2*L-2,2*L+3))+[L+114,L+115,L+116,3*L+114,3*L+115,3*L+116,7*L+5,20011]: direct(h)
    print('  direct ok')
