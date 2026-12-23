"""Arb enclosures of the two constants.  socks: l0=max c^2/(1+c^2)-c^2 K(c), K=int t e^{-ct-t^2/2}.
shoes: l*=max c^2/(1+c^2)-2c(J(c)-J(2c)), J(a)=int e^{-at-t^2}.  Also proves each maximiser is unique and isolates it."""
from flint import arb,ctx
ctx.prec=160
pi=arb.pi(); hull=lambda a,b:(arb(a)+arb(b))/2+(arb(b)-arb(a))/2*arb(0,1)
J=lambda a:pi.sqrt()/2*(a*a/4).exp()*(a/2).erfc(); J1=lambda a:a/2*J(a)-arb(1)/2; J2=lambda a:J(a)/2+a/2*J1(a)
m0=lambda c:(pi/2).sqrt()*(c*c/2).exp()*(c/arb(2).sqrt()).erfc(); m0p=lambda c:c*m0(c)-1; m0pp=lambda c:m0(c)+c*m0p(c)
K=lambda c:1-c*m0(c); K1=lambda c:-m0(c)-c*m0p(c); K2=lambda c:-2*m0p(c)-c*m0pp(c)
X=lambda c:1-1/(1+c*c); X1=lambda c:2*c/(1+c*c)**2; X2=lambda c:(2-6*c*c)/(1+c*c)**3
S={"socks":(lambda c:c*c*K(c),lambda c:2*c*K(c)+c*c*K1(c),lambda c:2*K(c)+4*c*K1(c)+c*c*K2(c),'1.514',18),
   "shoes":(lambda c:2*c*(J(c)-J(2*c)),lambda c:2*(J(c)-J(2*c))+2*c*(J1(c)-2*J1(2*c)),
            lambda c:4*(J1(c)-2*J1(2*c))+2*c*(J2(c)-4*J2(2*c)),'1.5622',18)}
for name,(Y,Y1,Y2,c0,_) in S.items():
    a,b=arb(c0)-arb('.02'),arb(c0)+arb('.02'); a,b=arb(a.mid()),arb(b.mid())
    n=200; ok=all((X2(z)-Y2(z))<0 for z in (hull(a+(b-a)*i/n,a+(b-a)*(i+1)/n) for i in range(n)))
    assert ok and X1(a)-Y1(a)>0 and X1(b)-Y1(b)<0
    lo,hi=a,b
    for _ in range(110):
        m=arb(((lo+hi)/2).mid()); d=X1(m)-Y1(m)
        if d>0: lo=m
        elif d<0: hi=m
        else: break
    c=hull(lo,hi); val=X(c)-Y(c); L=arb((X(arb(c.mid()))-Y(arb(c.mid()))).lower())
    # elsewhere: Y increases with c, X<L for c^2<L/(1-L); for c>=8: 1-Y<=4/c^2
    def closed(p,q,dep=0):
        if X(q)-Y(p)<L: return 1
        assert dep<40; mm=arb(((p+q)/2).mid()); return closed(p,mm,dep+1)+closed(mm,q,dep+1)
    nb=closed(arb('.4'),a)+closed(b,arb(8))
    assert X(arb('.4'))<L and arb(4)/64<L
    print(name,"argmax",c.str(30),"max",val.str(30),"| concave near it, boxes elsewhere",nb)
