"""Check proof.md §3 small-case seeds by literal L(L(T)) BFS, recover (7)
by finite differences, check the Pell table and norm identity, then run the
Pell iteration and verify a few resulting large trees by BFS."""
import sys
from formula_test import W, line
seeds = {1:[[21,1,2,3]], 2:[[14,1,2,8,11]], 3:[[13,1],[1,1,6]], 4:[[19,1],[2],[1,1]]}
table = {1:(3,1,-6,-9,21,-279,45,21,153,161,24), 2:(6,4,-8,-8,30,-288,96,30,912,49,5),
         3:(4,2,-8,-16,22,-268,96,22,360,49,5), 4:(3,1,-8,-20,19,-352,84,19,200,55,6)}
def tree(groups):
    adj=[[] for _ in groups]
    def add(u,v): adj[u].append(v); adj[v].append(u)
    for i in range(len(groups)-1): add(i,i+1)
    for i,g in enumerate(groups):
        for l in g:
            prev=i
            for _ in range(l): adj.append([]); add(prev,len(adj)-1); prev=len(adj)-1
    return adj
def F(groups): adj=tree(groups); return W(line(line(adj)))-W(adj)
def shift(groups,x,y):
    out=[]; first=True
    for g in groups:
        ng=[]
        for l in g:
            ng.append(l+(x if first else y)); first=False
        out.append(ng)
    return out
allok=True
for s,g in seeds.items():
    R,A,B,C,F1,G1,Z,U0,V0,p,q = table[s]
    f00=F(g)
    vals={(x,y):2*F(shift(g,x,y)) for x in range(3) for y in range(3)}
    ok = f00==0 and all(vals[(x,y)]==A*x*x+2*B*x*y+C*y*y+F1*x+G1*y for (x,y) in vals)
    ok &= Z==B*B-A*C and U0==F1 and V0==B*F1-A*G1 and p*p-Z*q*q==1 and A>0 and Z>0 and B<0 and U0>0 and V0>0
    # degree / R check
    adj=tree(g); from math import comb; ok &= sum(comb(len(a)-1,2) for a in adj)==R
    # norm identity on a grid
    for x in range(-5,6):
        for y in range(-5,6):
            U=2*A*x+2*B*y+U0; V=2*Z*y+V0; twoF=A*x*x+2*B*x*y+C*y*y+F1*x+G1*y
            ok &= V*V-Z*U*U-(V0*V0-Z*U0*U0)==-4*A*Z*twoF
    # Pell iteration: find order of matrix mod 2AZ, take 1-2 multiples, verify big tree by BFS
    mod=2*A*Z; M=(p%mod,q%mod,(Z*q)%mod,p%mod); P=M; order=1
    def mul(X,Y): return ((X[0]*Y[0]+X[1]*Y[2])%mod,(X[0]*Y[1]+X[1]*Y[3])%mod,(X[2]*Y[0]+X[3]*Y[2])%mod,(X[2]*Y[1]+X[3]*Y[3])%mod)
    while P!=(1%mod,0,0,1%mod): P=mul(P,M); order+=1
    U,V=U0,V0; found=[]
    for it in range(1,order*2+1):
        U,V=p*U+q*V, Z*q*U+p*V
        if it%order==0:
            assert (V-V0)%(2*Z)==0; y=(V-V0)//(2*Z); assert (U-U0-2*B*y)%(2*A)==0; x=(U-U0-2*B*y)//(2*A)
            found.append((x,y))
    big=[]
    for (x,y) in found:
        gg=shift(g,x,y); n=sum(map(sum,gg))+len(gg)
        if n<=2500: big.append((x,y,F(gg)))
        else: big.append((x,y,'skip n=%d'%n))
    print("seed",s,"ok" if ok else "FAIL","order",order,"iterates",big)
    allok&=ok
print("ALL OK" if allok else "SOME FAIL")
