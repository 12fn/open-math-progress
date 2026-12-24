"""Theorem E (averaged model): greedy keeps at least half; random test in floating point, plus the exact constants."""
import sys,random,math
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def Lq(a,c):
    t=a*0+1;s=a*0
    for j in range(c): s+=t; t=t*a/(j+1)
    p=t*c/(c-a); return p/(s+p)*a/(c-a)
assert Lq(F(1,2),1)-Lq(F(1,2),2)==F(7,15)
reached=0
for c in range(2,40):
    assert Lq(F(c,2),c)<=F(1,3)
    for i in range(1,40):
        a=F(c*i,40)
        assert Lq(a,c+1)<=Lq(a,c)*(c-a)/(c+1-a)
        if Lq(a,c)>=a: reached+=1; assert a>=c-1 and Lq(a,c)-Lq(a,c+1)>F(7,15)
assert reached==74,reached
def T(r,c,n):
    lo,hi=0.,min(x/y for x,y in zip(c,r))
    for _ in range(70):
        m=(lo+hi)/2
        if sum(y*m+Lq(y*m,x) for x,y in zip(c,r))<n: lo=m
        else: hi=m
    return lo
rg=random.Random(5); w=0; nets=0
def allocs(M,C):
    if M==1: yield (C,); return
    for a in range(1,C-M+2):
        for q in allocs(M-1,C-a): yield (a,)+q
for _ in range(400):
    M=rg.randint(2,4); r=[2.718**rg.uniform(0,2) for _ in range(M)]; n=sum(r)*rg.uniform(.3,3); g=(1,)*M
    for C in range(M+1,M+7):
        g=max((g[:i]+(g[i]+1,)+g[i+1:] for i in range(M)),key=lambda c:T(r,c,n))
        l=1-T(r,g,n)/max(T(r,c,n) for c in allocs(M,C)); assert math.isfinite(l) and -1e-9<l<.5; w=max(w,l); nets+=1
assert nets==2400 and w<1e-9,(nets,w)
print("no loss above 1e-9 in 400 small random averaged networks, 6 server numbers each")
# one centre with workload 1 and K with workload 3.15, n = 5.4 K (kinds of equal centres grouped)
K=2000; n=5.4*K; R=3.15
def TG(l,cn):
    lo,hi=0.,min([l/1.]+[c/R for c in cn if cn[c]])
    for _ in range(80):
        m=(lo+hi)/2
        if m+Lq(m,l)+sum(k*(R*m+Lq(R*m,c)) for c,k in cn.items() if k)<n: lo=m
        else: hi=m
    return lo
l=1; cn={1:K}
for _ in range(3*K):                         # C = 4K+1
    o=[(TG(l+1,cn),0)]
    for c in list(cn):
        if cn[c]:
            d=dict(cn); d[c]-=1; d[c+1]=d.get(c+1,0)+1; o.append((TG(l,d),c))
    v,c=max(o)
    if c: cn[c]-=1; cn[c+1]=cn.get(c+1,0)+1
    else: l+=1
g=TG(l,cn); b=TG(1,{4:K}); assert l==2 and cn[3]==1 and cn[4]==K-1 and abs(1-g/b-.04543)<1e-5
print("averaged model, K =",K,"greedy light",l,{c:k for c,k in cn.items() if k},"loss",round(1-g/b,5))
print("CHECK PASSED")
