"""Referee r4. End-to-end exact test at rational points: regions (a)-(e) as printed, closed edges included.
V is solved from the vector field at each point (no stored formula); then 1-X^2Z-LV1=(c1/Th)[S+(om2 Th-La)phi^2] is expanded and S written as a square plus a positive form."""
import random,sys
from fractions import Fraction as F
from flint import fmpq,fmpq_mat
from r2_quant import cells,params,solve
def add(a,b,k=1):
    r=dict(a)
    for e,c in b.items():
        r[e]=r.get(e,0)+k*c
    return {e:c for e,c in r.items() if c}
def mul(a,b):
    r={}
    for e,c in a.items():
        for f,d in b.items(): t=(e[0]+f[0],e[1]+f[1],e[2]+f[2]); r[t]=r.get(t,0)+c*d
    return {e:c for e,c in r.items() if c}
sc=lambda a,k:{e:c*k for e,c in a.items() if c*k}
def diff(a,i): return {tuple(e[j]-(j==i) for j in range(3)):c*e[i] for e,c in a.items() if e[i]}
X={(1,0,0):F(1)};Y={(0,1,0):F(1)};Z={(0,0,1):F(1)};one={(0,0,0):F(1)}
def lie(s,b,q):
    f=(add(sc(Y,s),X,-s), add(add(sc(X,q+1),Y,-1),mul(X,Z),-q), add(sc(mul(X,Y),b),Z,-b))
    return lambda V: add(add(mul(diff(V,0),f[0]),mul(diff(V,1),f[1])),mul(diff(V,2),f[2]))
mm=[(i,j,l) for i in range(5) for j in range(5) for l in range(5) if 0<i+j+l<=4 and (i+j)%2==0]
fq=lambda v:fmpq(v.numerator,v.denominator)
def solveV(L,rhs):
    cols=[L({m:F(1)}) for m in mm]; rows=sorted(set(rhs).union(*cols)); A=fmpq_mat(len(rows),19,[fq(F(c.get(t,0))) for t in rows for c in cols+[rhs]])
    R,rk=A.rref(); assert rk==18 and all(R[i,i]==1 for i in range(18)),'no V'
    v=[R[i,18] for i in range(18)]; return {m:F(int(c.p),int(c.q)) for m,c in zip(mm,v) if c!=0}
def verify(B,s,r,a,c,rho):
    m=s/(B+1)-1; rH=s*(s+B+3)/(s-B-1); x=(r-1)/(rH-1); q=r-1
    s_,q_,k,mu,R,om2=params(B,m,x,a,c,rho(B)); assert s_==s and q_==q and om2==B*(rH+s)
    H,p,La,Th=solve(s,B,q,k,mu,R); P=p*q; d=2*s-B
    cond=(H>0, q*q*H>B*B*P*P, H>B*R*R, om2*Th>=La and (x==1)==(om2*Th==La), La>0)
    if not all(cond): return cond
    L=lie(s,B,q); u=add(mul(X,X),one,-1); W=add(one,Z,-1); D=add(Y,X,-1); phi=add(u,W,2*s/B); p1=L(phi); Fp=add(add(L(p1),p1,k),phi,mu)
    WW,DD=mul(W,W),mul(D,D)
    sq=add(Fp,add(sc(WW,P),DD,R),B*d); form=add(add(sc(mul(WW,WW),q*q*H-B*B*P*P),mul(WW,DD),(B+1)*q*H-2*B*B*P*R),mul(DD,DD),B*(H-B*R*R))
    assert (B+1)*q*H-2*B*B*P*R>0
    S=add(mul(sq,sq),form,d*d)
    V=solveV(L,add(add(sc(mul(phi,phi),La),mul(p1,p1),-Th),S,-1))
    c1=B*(s-B-1)/(2*s*(s+1)*d*d); bound=add(one,mul(mul(X,X),Z),-1)
    V1=solveV(L,add(bound,add(S,mul(phi,phi),om2*Th-La),-c1/Th))         # existence of V1 is the whole theorem at this point
    assert add(add(bound,L(V1),-1),add(S,mul(phi,phi),om2*Th-La),-c1/Th)=={} and c1/Th>0
    return True
def cell_for(B,s):
    m=s/(B+1)-1
    return [i for i,((lo,hi),(ml,mh),*_) in cells.items() if lo<=B and (hi is None or B<=hi) and ml<=m<=mh and m>0]
if __name__=='__main__':
    random.seed(1222); rr=lambda lo,hi,edge=.15:(lo if random.random()<edge else hi if random.random()<edge else lo+(hi-lo)*F(random.randint(1,9999),10000))
    regs={'a':lambda:((B:=random.choice([F(1,10),rr(F(1,10),F(1)),rr(F(1),F(50)),F(10)**random.randint(2,9)*F(random.randint(1,99),10)])),F(12,5)),
     'b':lambda:(random.choice([rr(F(1,10),F(40)),rr(F(40),F(500))]),F(3)),'c':lambda:(rr(F(1,10),F(8,3)),F(16)),'d':lambda:(rr(F(1),F(4)),F(13)),'e':lambda:(F(8,3),F(180,11))}
    N=int(sys.argv[1]) if len(sys.argv)>1 else 200; used={}
    for nm,g in regs.items():
        n=0
        while n<N:
            B,top=g(); sm=top*(B+1); t=random.random(); s=sm if t<.2 else (B+1)*(1+F(1,10**random.randint(1,6))) if t<.35 else (B+1)+(sm-B-1)*F(random.randint(1,999),1000)
            if s<=B+1 or s>sm: continue
            rH=s*(s+B+3)/(s-B-1); t=random.random(); r=rH if t<.2 else 1+(rH-1)*(F(1,10**random.randint(1,8)) if t<.4 else 1-F(1,10**random.randint(1,8)) if t<.5 else F(random.randint(1,999),1000))
            cs=cell_for(B,s); assert cs,('GAP',B,s)
            for i in cs:
                _,_,a,c,rho=cells[i]; v=verify(B,s,r,a,c,rho); assert v is True,(nm,i,B,s,r,v); used[i]=used.get(i,0)+1
            n+=1
        print('region',nm,N,'points exact',flush=True)
    print('cells exercised',dict(sorted(used.items())))
