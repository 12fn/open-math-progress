"""Interval certificate for Theorem L': start with NO ants inside, f=b=1, p_sv=p_vd=1/2, p_sw=p_wd=2, p_vx=p_xv=Z (called Q below), scaled pheromone.
Intervals of mpmath, rounded outwards, 400 bits, one variable per edge, no use of the symmetry.
Runs the exact model until every hypothesis (L.0), (L.1) of Theorem L is certified at one time T."""
import sys
if not __debug__: sys.exit("run without -O")
from mpmath import iv, mp, mpf
iv.prec=400; mp.dps=30
I=iv.mpf
def q(a,b): return I(a)/I(b)
def lo(x): return x.a
def hi(x): return x.b
def cert(e,m,K,Q,Tmax):
    assert hi(K)<lo(m) and hi(m)<1
    sv=vd=I(1)/2; sw=wd=I(2); vx=xv=Q; Fv=Fx=Fw=Bv=Bx=Bw=I(0); s=I(1)
    for t in range(Tmax+1):
        if t>0:
            M=(Fv+Fx+Bv+Bx)/(2*s); om=(Fv+Bv-Fx-Bx)/(2*s*M)
            if hi(om)<0 or lo(om)>0:
                o2=om*om; eta=e*o2/400; E=(1+om)/2; O=(1-om)/2; h=eta/2
                c=[lo(m-(1-e*e*o2/12))>=0, lo(K-(1-e*e*o2/10))>=0, hi(M*e*e*o2)<=300, hi(o2)<=1]
                for g,w in ((Fv,E),(Bv,E),(Fx,O),(Bx,O)):
                    d=g/(s*M)-w; c+=[lo(d)>=-lo(h), hi(d)<=lo(h)]
                y0=e**3*o2*o2/220000
                c+=[hi(sv/(s*M))<=lo(y0), hi(vd/(s*M))<=lo(y0)]
                c+=[lo(z/(s*M)-(1-2*eta))>=0 for z in (vx,xv)]
                c+=[lo(z-(1+K)*(1-eta))>=0 for z in (sw,wd)]+[lo(z-K*(1-eta))>=0 for z in (Fw,Bw)]
                if all(c): return t,mp.nstr(mpf(om.mid),8),mp.nstr(mpf(M.mid),8),mp.nstr(mpf((sv/s).mid),4),mp.nstr(mpf(max((x.delta/x).b for x in (sv,vd,vx,Fv,Fx))),3)
        os=sv+sw; ov=vd+vx; iv_=sv+xv; id_=vd+wd
        a_sv=sv/os; a_sw=sw/os; a_vd=Fv*vd/ov; a_vx=Fv*vx/ov; a_xv=Fx; a_wd=Fw
        b_vd=vd/id_; b_wd=wd/id_; b_sv=Bv*sv/iv_; b_xv=Bv*xv/iv_; b_vx=Bx; b_sw=Bw
        Fv,Fx,Fw,Bv,Bx,Bw=m*(a_sv+a_xv),m*a_vx,K*a_sw,m*(b_vd+b_vx),m*b_xv,K*b_wd
        d=1-e; sv=d*sv+e*(a_sv+b_sv); vd=d*vd+e*(a_vd+b_vd); sw=d*sw+e*(a_sw+b_sw); wd=d*wd+e*(a_wd+b_wd); vx=d*vx+e*(a_vx+b_vx); xv=d*xv+e*(a_xv+b_xv); s=s*m
    return None
def show(n,d,mt,kt,k,r): print(f"eps {n}/{d}  1-m {mt}  1-K {kt}  Z 1e{k}: certified at T={r[0]}  omega={r[1]}  M={r[2]}  p_sv~{r[3]}  relative width {r[4]}",flush=True)
# eps, 1-m=1e-l, 1-K=1.1e-l, Z=1e+k, and the printed T and omega
for n,d,l,k,T,om in ((2,10,6,40,271,'0.0396'),(5,10,4,30,83,'0.0825'),(9,10,4,60,37,'0.107'),(99,100,4,200,32,'-0.110')):
    r=cert(q(n,d),1-I(1)/I(10)**l,1-I(11)/I(10)**(l+1),I(10)**k,2500)
    assert r and r[0]==T and "%.3g"%float(r[1])=="%.3g"%float(om),(n,d,r)
    show(n,d,f"1e-{l}",f"1.1e-{l}",k,r)
for n,d,kn,k in ((9,10,90,60),(5,10,16,30)):   # the two examples followed by check_empty_long.py (wider gap between K and m)
    r=cert(q(n,d),1-I(1)/I(10)**4,1-I(kn)/I(10)**5,I(10)**k,2500); assert r,(n,d)
    show(n,d,"1e-4",f"{kn}e-5",k,r)
print("ALL OK")
