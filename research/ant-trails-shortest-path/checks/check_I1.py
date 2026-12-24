"""Tests the statement and every inequality of Theorems I1 and J and Lemma I.0 (proof.md) with the full model, corners of the start box included.
Edge list, the source's own units, 80 digits. usage: check_I1.py seed
Note: in I1 the printed share on s-u may be larger at the end than at the start. The scent on s-a starts huge and shrinks first. The scent on s-u itself falls
every two steps, and that is what is asserted."""
import sys, random
if not __debug__: sys.exit("refuses to run under -O")
from decimal import Decimal as D, getcontext
getcontext().prec=80
E=[('s','u'),('u','d'),('u','x'),('x','u'),('s','a'),('a','b'),('b','d')]
def run(eps,ph,F,B,f,b,m,T,c,al):
    dl=1-eps; k=dl/eps; r=1-eps**2/16; eta=eps/50; Gam=eps*c/50; tol=D(10)**-60
    xs=[];zs=[];SG=D(0);U0,V0,X0,W0=F['u'],B['u'],F['x'],B['x']; sh0=None
    for t in range(T+1):
        F['s'],B['d']=f(t),b(t)
        O={};I={}
        for e in E: O[e[0]]=O.get(e[0],0)+ph[e]; I[e[1]]=I.get(e[1],0)+ph[e]
        phi=lambda v:F[v]*k/O[v]; bet=lambda v:B[v]*k/I[v]
        x,z=ph[E[0]]/k,ph[E[1]]/k
        assert phi('s')<=D('.5')+eta+tol and bet('d')<=D('.5')+eta+tol,(t,phi('s'))
        assert min(ph[E[2]],ph[E[3]])/k>=c*(1-eps/50)-Gam-tol
        even=t%2==0
        for A,a0,a1 in ((F,U0,X0),(B,V0,W0)):
            assert abs(A['u']-(a0 if even else a1))<=SG+tol
        lim=1+D('.084')*eps if even else D('.042')*eps
        assert phi('u')<=lim+tol and bet('u')<=lim+tol
        SG+=(phi('s')+bet('u'))*x+(phi('u')+bet('d'))*z; assert SG<=Gam
        xs.append(x);zs.append(z)
        if t>1: assert xs[-1]<=r*xs[-3]*(1+tol) and zs[-1]<=r*zs[-3]*(1+tol)
        if t in(0,T): sh=(ph[E[0]]/O['s'],ph[E[1]]/I['d']); sh0=sh0 or sh
        fw={e:F[e[0]]*ph[e]/O[e[0]] for e in E}; bw={e:B[e[1]]*ph[e]/I[e[1]] for e in E}
        ph={e:dl*(ph[e]+fw[e]+bw[e]) for e in E}
        F={v:D(0) for v in 'sduxab'}; B=dict(F)
        for e in E:
            if e[1]!='d': F[e[1]]+=m[e[1]]*fw[e]
            if e[0]!='s': B[e[0]]+=m[e[0]]*bw[e]
    return sh0,sh,SG/Gam
R=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); n=0; mxG=0
pick=lambda lo,hi: R.choice([lo,hi,lo+(hi-lo)*D(R.random())])
for eps in map(D,('.05','.1','.3','.5','.7','.9','.99')):
    k=(1-eps)/eps; one={v:D(1) for v in 'uxab'}
    for rep in range(6):
        c=D(10)**R.randint(-2,2); al=D(10)**R.randint(-2,2); f0=pick(D(0),D(5)); b0=pick(D(0),D(5)); xi=eps**3*c/10**4; th=eps/50
        kap=2*al*(1+1/eps)+abs(f0-b0)+D('2.4')*xi; t1=15*kap/(eps*al)
        if t1*eps>3000: continue
        Y=max(D(0),f0+b0-2*al-2*al/eps)+kap*(1-eps)**(-t1)
        ph=dict(zip(E,[xi*pick(D('.01'),D(1)),xi*pick(D('.01'),D(1)),c*pick(1-th,D(3)),c*pick(1-th,D(3)),Y,D(R.random())+1,Y]))
        F={'u':c*pick(1-th,1+th),'x':c*pick(D(0),th),'a':max(D(0),f0-al),'b':max(D(0),f0-2*al),'s':0,'d':0}
        B={'u':c*pick(1-th,1+th),'x':c*pick(D(0),th),'b':max(D(0),b0-al),'a':max(D(0),b0-2*al),'s':0,'d':0}
        s0,s1,g=run(eps,{e:v*k for e,v in ph.items()},F,B,lambda t:f0+al*t,lambda t:b0+al*t,one,int(t1)+2000,c,al); n+=1; mxG=max(mxG,g)
        # J: constant inflow 1, long path loses lam=.07 eps in total
        lam=D('.07')*eps; ma=1-lam*D(R.random()); mb=(1-lam)/ma; m=dict(one); m['a'],m['b']=ma,mb; xi=eps**3/10**4
        ph=dict(zip(E,[xi*pick(D('.01'),D(1)),xi*pick(D('.01'),D(1)),pick(1-th,D(3)),pick(1-th,D(3)),2-lam,D(1),2-lam]))
        F={'u':pick(1-th,1+th),'x':pick(D(0),th),'a':ma,'b':1-lam,'s':0,'d':0}; B={'u':pick(1-th,1+th),'x':pick(D(0),th),'b':mb,'a':1-lam,'s':0,'d':0}
        j0,j1,g=run(eps,{e:v*k for e,v in ph.items()},F,B,lambda t:D(1),lambda t:D(1),m,3000,D(1),D(0)); n+=1; mxG=max(mxG,g)
        assert j1[0]<j0[0] and j1[1]<j0[1]
    print("1-delta",eps,"last start: share on s-u in I1 %s -> %s;  in J %s -> %s"%tuple(format(q,".1e") for q in (s0[0],s1[0],j0[0],j1[0])),flush=True)
print("runs",n,"largest drift/allowed %.3f"%mxG,"\nALL OK")
