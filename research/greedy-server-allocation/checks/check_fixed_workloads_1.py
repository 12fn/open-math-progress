"""Theorem B, program 1.  (i) the lemma 0 <= phi_c < 1 in exact fractions on a grid, with E|I(I-1)| <= 2 D^2;
(ii) monotone ratios E_c(z)/E_d(z);  (iii) for fixed workloads and one large N, greedy reaches the exact best
throughput for every C listed, by trying all allocations (exact integers, convolution)."""
import sys
from fractions import Fraction as F
from itertools import product
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def erl(c,a):
    t=F(1);s=F(1)
    for j in range(1,c+1): t=t*a/j; s+=t
    return t/s
cnt=0
for c in range(1,41):
    for i in range(0,20):
        a=c+F(i,20); B=erl(c,a); D=c-a+a*B; phi=c*(1-B-B*D)/(D*(1+D)); assert 0<=phi<1; cnt+=1
        EI2=c-D*(1+a-c); assert EI2-D<=2*D*D
        t=F(1);w=[t]
        for j in range(1,c+1): t=t*a/j; w.append(t)
        assert sum((c-n)*x for n,x in enumerate(w))/sum(w)==D and sum((c-n)**2*x for n,x in enumerate(w))/sum(w)==EI2
def E(c,z):          # F_{c+1}(cz)/((1-z)F_c(cz)) from the closed forms F_c = p_c/(1-y/c)
    y=c*z
    def p(m):
        t=F(1);s=F(1)
        for j in range(1,m): t=t*y/j; s+=(1-F(j,m))*t
        return s
    B=erl(c,y); D=c-y+y*B; v=p(c+1)/(1-y/(c+1))/p(c); assert v==c*(1+1/D)/(c+1-y); return v
assert cnt==800
pairs=0
for c in range(1,11):
    for d in range(c+1,12):
        r=[E(d,1+F(i,12*d))/E(c,1+F(i,12*d)) for i in range(12)]; pairs+=1; assert len(r)==12 and all(x<y for x,y in zip(r,r[1:]))
assert pairs==55
print("lemma grid",cnt,"ratios monotone")
def f(r,c,N):
    v=[F(1)]
    for n in range(1,N+1): v.append(v[-1]*r/min(n,c))
    return v
def run(rho,N,Cmax):
    from math import lcm
    M=len(rho); cm=Cmax-M+1; S=1
    for i in range(1,cm+1): S=lcm(S,i)
    fs={}
    for i,r in enumerate(rho):
        for c in range(1,cm+1):
            t=1;l=[1];den=1
            for n in range(1,N+1):
                q,z=divmod(l[-1]*r*S,min(n,c)); assert z==0; l.append(q)
            fs[i,c]=l
    memo={}
    def pre(a):
        if len(a)==1: return fs[0,a[0]]
        if a not in memo:
            x=pre(a[:-1]); y=fs[len(a)-1,a[-1]]; memo[a]=[sum(x[i]*y[s-i] for i in range(s+1)) for s in range(N+1)]
        return memo[a]
    tv={}
    def th(a):
        if a not in tv:
            x=pre(a[:-1]); y=fs[M-1,a[-1]]
            tv[a]=F(sum(x[i]*y[N-1-i] for i in range(N)),sum(x[i]*y[N-i] for i in range(N+1)))
        return tv[a]
    g=(1,)*M
    for C in range(M+1,Cmax+1):
        g=max((tuple(v+(k==i) for k,v in enumerate(g)) for i in range(M)),key=th)
        best=max(th(a) for a in product(range(1,C-M+2),repeat=M) if sum(a)==C)
        if th(g)!=best: return C
    return None
nets=0
for rho,N,C in (((1,2,3),60,9),((2,3,4),60,9),((1,1,2),60,9),((3,3,3),40,9),((2,3,5),80,10),((1,2,2,3),60,9),((1,2,3,4),60,10)):
    b=run(rho,N,C); print(rho,"N",N,"C up to",C,"greedy best" if b is None else ("fails at C",b)); assert b is None; nets+=1
assert nets==7
print("CHECK PASSED")
