"""Certified (Arb balls) check of the small-eps region of the shoes inequality (proof.md, Lemma S6).
For every c in [0.49,4] and every 0<eps<=E0 it proves  Dhat = l(c)-(Y-Ytilde) < l* := max_a l(a), from
   (Y-Ytilde)/eps >= int_0^6 r - eps*( int|g''|/8 + int|r'|/2 + sum eps*h ) - 1e-8      (Lemma S6)
and, away from the maximiser, the extra room (l* - l(c))/E0.
usage: shoes_small_eps.py E0 nc nt nh nl [lower=z]   (nc c-boxes; t-cells of [0,6]: nt for int r, nh | nt for |g''|,|r'|, nl for h)
lower=z tests l*-z in place of l* and stops at the first c-box that cannot be certified (exit 1)."""
import sys
from flint import arb,ctx
ctx.prec=64
E0=arb(sys.argv[1]); nc,nt,nh,nl=map(int,sys.argv[2:6]); assert nt%nh==0; T=arb(6); D0=T*E0; assert D0<0.5
def box(lo,w,i): return lo+w*arb(i+0.5)+arb(0,1)*w/2
up=lambda z:arb(z.upper()); ab=lambda z:up(abs(z))
pos=lambda z:up(z) if z.upper()>0 else arb(0)
J=lambda a:arb.pi().sqrt()/2*(a*a/4).exp()*(a/2).erfc()                 # int e^{-at-t^2}
Yt=lambda c:2*c*(J(c)-J(2*c)); ell=lambda c:c*c/(1+c*c)-Yt(c)
Lstar=arb(ell(arb('1.562239')).lower())                                 # a lower bound for l*
ALT=[a[6:] for a in sys.argv if a.startswith('lower=')]
if ALT: Lstar-=arb(ALT[0])
def funcs(c,t):
    e1=(-c*t-t*t).exp(); e2=(-2*c*t-t*t).exp(); d1,d2=c+2*t,2*c+2*t
    E1=c*c*t/2-c+c*t*t-t**3/2-t/2;  dE1=c*c/2+2*c*t-3*t*t/2-arb(1)/2
    E2=c*c*t-c-(t+c)/2;             dE2=c*c-arb(1)/2
    return e1,e2,d1,d2,E1,dE1,E2,dE2
def rfun(c,t):
    e1,e2,_,_,E1,_,E2,_=funcs(c,t); return 2*c*(e1*E1-e2*E2)
worst=None; w=arb('3.51')/nc; dt=T/nt; dh=T/nh; dl=T/nl
for i in range(nc):
    c=box(arb('0.49'),w,i); clo,chi=arb(c.lower()),arb(c.upper())
    Ir=G2=R1=Hs=arb(0)
    for j in range(nh):
        t=box(arb(0),dh,j); e1,e2,d1,d2,E1,dE1,E2,dE2=funcs(c,t)
        G2+=dh*ab(2*c*(e1*(d1*d1-2)-e2*(d2*d2-2)))
        R1+=dh*ab(2*c*(e1*(dE1-d1*E1)-e2*(dE2-d2*E2)))
    for j in range(nl):
        t=box(arb(0),dl,j); e1,e2,_,_,_,_,E2,_=funcs(c,t)
        H1=c**3*t/3+c*c*t*t+t**4/(3*(1-D0))+t*t/4
        H2=3*c*c/4+(t+c)**2/4
        h=2*c*(e1*H1+e2*(H2+(ab(E2)+E0*H2)**2/2*(E0*pos(E2)+E0*E0*H2).exp()))
        Hs+=(dl+E0)*up(h)
    for j in range(nt): Ir+=dt*rfun(c,dt*arb(j+0.5))
    Ir-=dt/4*R1                                                         # |int_cell r - dt r(mid)| <= dt/4 * int_cell-sup|r'|*dt
    C1=G2/8+R1/2+Hs
    room=Lstar-(chi*chi/(1+chi*chi)-Yt(clo)); room=arb(room.lower())    # Ytilde increases with c
    m=arb(Ir.lower())-E0*C1-arb(10)**-8+(room/E0 if room>0 or ALT else 0)
    # near the maximiser room may come out <=0 only because of the box width; then no credit is taken:
    # the needed statement there is Y>Ytilde, which gives Dhat<l(c)<=l*. (With lower=z that argument is gone, so the negative room counts.)
    if worst is None or m.lower()<worst[0]: worst=(m.lower(),c)
    if ALT and not worst[0]>0: break
    if i%max(1,nc//12)==0: print(c.str(5),"int r >=",Ir.lower().str(5,radius=False),"C1<=",C1.upper().str(5,radius=False),"margin",m.lower().str(5,radius=False),flush=True)
print("WORST margin",worst[0].str(6,radius=False),"at c =",worst[1].str(6),"CERTIFIED" if worst[0]>0 else "FAILED","for eps <=",sys.argv[1])
if not worst[0]>0: sys.exit(1)
