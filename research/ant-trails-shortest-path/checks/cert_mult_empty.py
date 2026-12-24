"""Interval certificate for Theorem N': the ORIGINAL model, nothing is lost, inflow A^t at s and at d, NO ants inside at time 0,
s->v->d against s->w1->w2->d, pair v<->x. Start scent in original units: 1/2 on s-v, v-d; 2 on the three long edges; Z (called Q below) on v-x, x-v.
Steps with outward rounding (400 bits) until all hypotheses (N.0), (N.1) of Theorem N hold (clock restarted at T, inflow scale A^T each). No use of symmetry."""
import sys
if not __debug__: sys.exit("run without -O")
from mpmath import iv, mp, mpf
iv.prec=400; mp.dps=30
I=iv.mpf
def cert(dl,A,Q,Tmax):
    m=1/A; e=1-dl/A; u=(1-e)/e; K=m*m; L=3; assert A.a>1 and dl.b<1
    sv=vd=I(1)/2; w=[I(2)]*3; vx=xv=Q; Fv=Fx=F1=F2=Bv=Bx=B1=B2=I(0); At=I(1)
    for t in range(Tmax+1):
        if t>0:
            N=2*At; M=(Fv+Fx+Bv+Bx)/(2*N); sg=(Fv+Bv-Fx-Bx)/(4*N*M); rho=I(1)/2
            if sg.a>0 or sg.b<0:
                s2=sg*sg; q=e*e*s2; eta=e*s2/100; y0=e**3*s2*s2/1100; h=(eta/2).a
                c=[(q/(4*L)-(1-m)).a>=0, s2.b<=I(1).a/4]
                for g,x in ((Fv,rho+sg),(Bv,rho+sg),(Fx,rho-sg),(Bx,rho-sg)):
                    d=g/(N*M)-x; c+=[d.a>=-h, d.b<=h]
                for y in (sv,vd): c+=[(y0*M*N*u-y).a>=0, (y0*6/q*N*u-y).a>=0]
                for a in (vx,xv): c.append((a-(1-2*eta)*M*N*u).a>=0)
                for a in (w[0],w[2]): c.append((a-(1+K)*At*u*(1-eta)).a>=0)
                for g,x in ((F1,m),(F2,m*m),(B2,m),(B1,m*m)): c.append((g-x*At*(1-eta)).a>=0)
                if all(c): return t,mp.nstr(mpf(sg.mid),7),mp.nstr(mpf(M.mid),7)
        os=sv+w[0]; od=vd+w[2]; ov=vd+vx; nv=sv+xv
        fs=At*sv/os; f0=At*w[0]/os; bd=At*vd/od; b2=At*w[2]/od
        fvd=Fv*vd/ov; fvx=Fv*vx/ov; bsv=Bv*sv/nv; bxv=Bv*xv/nv
        sv2=dl*(sv+fs+bsv); vd2=dl*(vd+fvd+bd); vx2=dl*(vx+fvx+Bx); xv2=dl*(xv+Fx+bxv)
        w=[dl*(w[0]+f0+B1),dl*(w[1]+F1+B2),dl*(w[2]+F2+b2)]
        Fv,Fx,Bv,Bx,F2,F1,B1,B2=fs+Fx,fvx,bd+Bx,bxv,F1,f0,B2,b2
        sv,vd,vx,xv=sv2,vd2,vx2,xv2; At=At*A
    return None
# delta, A-1=1e-l, Z=1e+k, and the printed T and sigma
for n,d,l,k,T,sg in ((1,100,4,200,27,'0.0756'),(1,10,4,60,32,'-0.0713'),(1,2,5,40,73,'0.0468'),(8,10,6,60,235,'0.0264')):
    r=cert(I(n)/d,1+I(1)/I(10)**l,I(10)**k,3000)
    assert r and r[0]==T and "%.3g"%float(r[1])=="%.3g"%float(sg),(n,d,r)
    print(f"delta {n}/{d}  A-1 1e-{l}  Z 1e{k}: certified at T={r[0]}  sigma={r[1]}  M={r[2]}",flush=True)
print("ALL OK")
