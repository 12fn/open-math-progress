"""Section J of proof.md, exact degenerate case: a zero-loss cycle through a zero-loss vertex of the only s-d path, s->v->d and v->x->v.
Exact fractions, and floating runs with and without a loss of ten percent at x."""
from fractions import Fraction as Q
if not __debug__: raise SystemExit("refuses to run under -O")
import random
def step(p,F,B,f,b,dl,mx):
    sv,vd,vx,xv=p; Fv,Fx=F; Bv,Bx=B
    ov,iv=vd+vx,sv+xv
    f_=[f,Fv*vd/ov,Fv*vx/ov,Fx]; b_=[Bv*sv/iv,b,Bx,Bv*xv/iv]
    q=[dl*(p[i]+f_[i]+b_[i]) for i in range(4)]
    return q,(f_[0]+f_[3],mx*f_[2]),(b_[1]+b_[2],mx*b_[3])
for f,b,dl,c in [(Q(1),Q(2),Q(1,2),Q(3,7)),(Q(5),Q(1,3),Q(9,10),Q(4))]:
    k=dl/(1-dl)*(f+b); st=([k,k,c*k,c*k],(f*(1+c),f*c),(b*(1+c),b*c)); assert step(*st,f,b,dl,Q(1))==(st[0],st[1],st[2])
print("exact steady state with share 1/(1+c) on v->d for every c: ok")
R=random.Random(4)
for mx in (1.0,.9):
    out=[]
    for _ in range(12):
        p=[10**R.uniform(-2,2) for _ in range(4)];F=(R.random(),R.random());B=(R.random(),R.random());dl=R.uniform(.05,.9);f,b=R.random()+.1,R.random()+.1
        for t in range(20000): p,F,B=step(p,F,B,f,b,dl,mx)
        x=p[1]/(p[1]+p[2]); out.append(x)
    print("m_x",mx,"final share of v->d:"," ".join("%.4f"%x for x in out)); assert (max(out)<.9999) if mx==1 else min(out)>.99999
# The step above, against a general edge-list step written from equations (1)-(5), exact, from unequal random states.
E=[('s','v'),('v','d'),('v','x'),('x','v')]
def general(p,F,B,f,b,dl,mx):
    m={'v':Q(1),'x':mx}; F=dict(F,s=f,d=Q(0)); B=dict(B,d=b,s=Q(0))
    o={u:sum(p[i] for i in range(4) if E[i][0]==u) for u in 'svx'}; n={u:sum(p[i] for i in range(4) if E[i][1]==u) for u in 'vxd'}
    fw=[F[a]*p[i]/o[a] for i,(a,c) in enumerate(E)]; bw=[B[c]*p[i]/n[c] for i,(a,c) in enumerate(E)]
    return ([dl*(p[i]+fw[i]+bw[i]) for i in range(4)],{u:m[u]*sum(fw[i] for i in range(4) if E[i][1]==u) for u in 'vx'},{u:m[u]*sum(bw[i] for i in range(4) if E[i][0]==u) for u in 'vx'})
q=lambda:Q(R.randint(1,99),R.randint(1,99))
for _ in range(20):
    p=[q() for _ in range(4)]; F=(q(),q()); B=(q(),q()); f,b=q(),q(); dl=Q(R.randint(1,9),10); mx=Q(R.randint(5,10),10); G=(p,dict(zip('vx',F)),dict(zip('vx',B)))
    for t in range(3):
        p,F,B=step(p,F,B,f,b,dl,mx); G=general(*G,f,b,dl,mx); assert p==G[0] and F==(G[1]['v'],G[1]['x']) and B==(G[2]['v'],G[2]['x'])
print("agrees exactly with a general edge-list step in 60 comparisons"); print("ALL OK")
