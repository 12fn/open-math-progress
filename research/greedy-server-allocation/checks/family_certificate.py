"""Certificate for the family N >= 60: workloads (4, 9, 8(N-5)), N jobs, C = N+3 servers.

Write eps = 1/N, k = N - c3, S = number of jobs at centres 1 and 2.  Then
  TH*(workload of centre 3) = N - J,  J = sum l_s v_s max(s,k) / sum l_s v_s,
  l_s = sum_{i+j=s} f1(i) f2(j) with loads x = 1/(2(1-5eps)), y = 9/(8(1-5eps)),
  v_s = prod_{j<s} min(1-j eps, 1-k eps)   (0 <= s <= N).
l_s increases with eps, v_s decreases, so on a cell [e0,e1] every sum has two-sided bounds from the
end points.  Terms s > S0 = 45 < 60 <= N lie between 0 and 2(s+1) m^s max(s,k), m = 0.62.
All arithmetic is on integers scaled by 2**120, rounded outwards.  Every claim is asserted.
"""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
SC=1<<120; S0=45; E1=F(1,60)
def dn(q): return (q.numerator*SC)//q.denominator
def up(q): return -((-q.numerator*SC)//q.denominator)
def coeffs(x,c,rnd,top=S0):
    out=[];t=F(1)
    for n in range(top+1):
        if n: t=t*x/min(n,c)
        out.append(rnd(t))
    return out
m=F(62,100)
def tail(k):  # sum_{s>S0} 2(s+1) s m^s  (k <= S0), exact closed form through the ratio test
    s=S0+1; first=2*(s+1)*s*m**s; ratio=m*F(s+2,s)      # term ratio m(s+2)/s decreases in s
    assert ratio<1
    return first/(1-ratio)
TL=up(tail(5))
def load(e): return 1/(2*(1-5*e)), F(9,8)/(1-5*e)
def cell(e0,e1,confs):
    (x0,y0),(x1,y1)=load(e0),load(e1)
    assert max(x1,y1/2)<=m
    lo={};hi={}
    for c in (1,2,3): lo['x',c]=coeffs(x0,c,dn);hi['x',c]=coeffs(x1,c,up)
    for c in (2,3,4): lo['y',c]=coeffs(y0,c,dn);hi['y',c]=coeffs(y1,c,up)
    V={}
    res={}
    for a,b,k in confs:
        if k not in V:
            vl=[SC];vh=[SC];pl=ph=F(1)
            for s in range(1,S0+1):
                pl*=min(1-(s-1)*e1,1-k*e1); ph*=min(1-(s-1)*e0,1-k*e0)
                vl.append(dn(pl));vh.append(up(ph))
            V[k]=(vl,vh)
        vl,vh=V[k]; A,B=lo['x',a],lo['y',b]; A2,B2=hi['x',a],hi['y',b]
        nl=dl=nh=dh=0
        for s in range(S0+1):
            L=sum(A[i]*B[s-i] for i in range(s+1))//SC
            H=-(-sum(A2[i]*B2[s-i] for i in range(s+1))//SC)
            L=L*vl[s]//SC; H=-(-H*vh[s]//SC)
            dl+=L;dh+=H;nl+=L*max(s,k);nh+=H*max(s,k)
        nh+=TL;dh+=TL
        res[a,b,k]=(F(nl,dh),F(nh,dl))
    return res
CL=[ # (better, worse): J(better) < J(worse)
 ((1,2,3),(1,3,4)),((1,2,3),(2,2,4)),
 ((1,2,2),(1,3,3)),((1,2,2),(2,2,3)),
 ((1,3,2),(1,2,1)),((1,3,2),(2,2,2)),
 ((1,3,1),(2,3,2)),((1,3,1),(1,4,2)),
 ((2,2,1),(1,3,1))]
# certified gaps; the smallest ones come from stopping as soon as a cell is positive, see proof.md
GAPS=["0.481","0.505","0.234","0.256","0.00204","4.91e-07","0.00649","0.32","0.00362"]
CONF=sorted({t for p in CL for t in p})
def run():
    todo=[(F(0),E1)]; cells=0; worst=[None]*len(CL)
    while todo:
        e0,e1=todo.pop(); r=cell(e0,e1,CONF); gap=[r[w][0]-r[b][1] for b,w in CL]
        if min(gap)>0:
            cells+=1
            for i,g in enumerate(gap):
                if worst[i] is None or g<worst[i]: worst[i]=g
        else:
            assert e1-e0>F(1,10**6),("cannot separate",e0,e1)
            mid=(e0+e1)/2; todo+= [(e0,mid),(mid,e1)]
    return cells,worst
def exact(N,a,b,k):
    """J for one N straight from the definition, all s from 0 to N, no truncation and no rounding"""
    x,y=load(F(1,N)); A,B=(coeffs(x,a,F,N),coeffs(y,b,F,N)); num=den=F(0); v=F(1)
    for s in range(N+1):
        w=v*sum(A[i]*B[s-i] for i in range(s+1)); den+=w; num+=w*max(s,k); v*=F(min(N-s,N-k),N)
    return num/den
if __name__=='__main__':
    # the bounds of a cell that is one point must contain the exact value; this fails if the tail is left out
    inside=0
    for N in (60,75):
        r=cell(F(1,N),F(1,N),CONF)
        for t in CONF:
            lo,hi=r[t]; inside+=1; assert lo<exact(N,*t)<hi and hi-lo<F(1,1000),("bounds",N,t)
    assert inside==2*len(CONF)==26
    # step C of the proof: E(S-4)^+ < 1 for the open law at the largest loads
    x,y=load(E1); A,B=coeffs(x,1,up),coeffs(y,2,up); Al,Bl=coeffs(x,1,dn),coeffs(y,2,dn)
    num=sum(-(-sum(A[i]*B[s-i] for i in range(s+1))//SC)*max(s-4,0) for s in range(S0+1))+TL
    den=sum(sum(Al[i]*Bl[s-i] for i in range(s+1))//SC for s in range(S0+1))
    print("E(S-4)^+ <=",float(F(num,den))); assert 0<100*num<71*den
    cells,w=run(); print("cells",cells); assert cells==279 and ["%.3g"%g for g in w]==GAPS
    for (b,wo),g in zip(CL,w): print("J",b,"< J",wo,"certified gap >=",float(g))
    print("ALL CERTIFIED for 0 <= eps <= 1/60")
    print("CHECK PASSED")
