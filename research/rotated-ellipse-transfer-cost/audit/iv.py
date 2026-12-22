# Independent directed-rounding check of claim (4) with mpmath.iv; feasible orbit from (th1,th2,h) polar data.
from mpmath import iv, mp, mpf
import mpmath as m
iv.prec=200; mp.prec=200
def go(num,den,deg,th,h):
    e=iv.mpf(num)/den; al=iv.pi*deg/180; a=e*iv.sin(al/2); b=e*iv.cos(al/2)
    assert (1-a-b*b).a>0
    r=iv.sqrt(1-a); B=2*r*(1-r)
    # contacts at angles th, -th (rational); ecc vector (g,0); h rational; g chosen so contact is exact by symmetry
    th=iv.mpf(m.nstr(th,20)); c,s=iv.cos(th),iv.sin(th)
    # first endpoint has ecc (b,-a), contact at the angle that my optimiser gave (th1=th for first burn)
    q=1+b*c-a*s; hh=iv.mpf(m.nstr(h,20)); g=(hh*hh*q-1)/c
    assert abs(g).b<1 and q.a>0
    vr=g*s/hh; vt=(1+g*c)/hh; ur=b*s+a*c; ut=q
    C=2*iv.sqrt((vr-ur)**2+(vt-ut)**2)
    low=(B/C).a
    # upper: maximise M on a cover of v
    bb=iv.mpf(b.b); f=lambda l,r:(lambda v:1+(1-v*v)*(2/(1+bb*v)+1/(1+bb*v)**2))(iv.mpf([l,r]))
    cells=[(mpf(-1)+mpf(k)/500,mpf(-1)+mpf(k+1)/500) for k in range(1000)]
    for _ in range(26):   # branch and bound on the maximum of the bracket in (8)
        val=[(f(l,r).b,l,r) for l,r in cells]; lo=max(f(l,l).a for _,l,r in val)
        val=[z for z in val if z[0]>=lo]; best=max(z[0] for z in val)
        cells=[c for _,l,r in val for c in((l,(l+r)/2),((l+r)/2,r))]
    eps=B/(2*(1-e)); up=(B*iv.sqrt(iv.mpf(best))/(2*a*(1-eps)*(1-a/iv.sqrt(1-b*b)))).b
    # Packaging change: print one plain number per bound, the same with every mpmath version.
    p=lambda t:m.nstr(mp.make_mpf(t._mpi_[0]),20)
    return p(low),p(up)
import sys
for l in open('ivin.txt'):
    n,d,t0,h=l.split(); print(f"{n}/{d}",go(int(n),int(d),1,mpf(t0),mpf(h)),flush=True)
