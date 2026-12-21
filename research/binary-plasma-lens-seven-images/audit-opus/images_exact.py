"""Independent image count for h=1, core 1, centres (+-a,0), equal strength w, source (B,C).
Route 1 (exact): unknowns are the two deflection coefficients l=w/d+, n=w/d-, NOT v=D/u.
Route 2 (interval): exhaustive subdivision of a disk that provably contains every image,
using ball arithmetic, with a Krawczyk uniqueness test.  Needs python-flint, sympy."""
import sys, sympy as sp, flint
from flint import arb,fmpz_poly,fmpq
l,n=sp.symbols('l n')
flint.ctx.prec=300
def q2a(q): q=sp.Rational(q); return arb(int(q.p))/int(q.q)
def exact(a2,w,B,C,verbose=True):
    """a2=a^2 rational. Rescale l-coordinates so only a^2 and B/a enter: use x=a*xi, B=a*b."""
    a2,w,b,C=[sp.Rational(q) for q in (a2,w,B,C)]     # here B means B/a
    t=1+l+n
    f=sp.expand(l*(a2*(b-1-2*n)**2+C**2+t**2)-w*t**2)
    g=sp.expand(n*(a2*(b+1+2*l)**2+C**2+t**2)-w*t**2)
    sr=sp.subresultants(f,g,n)
    r=sp.Poly(sr[-1],l)
    lin=sp.Poly(sr[-2],n); assert lin.degree()==1
    # remove the two spurious points on t=0: a2(b-1-2n)^2+C^2=0 with n=-1-l
    sp0=sp.Poly(sp.expand(a2*(b+1+2*l)**2+C**2),l)
    k=0
    while True:
        qq,rem=sp.div(r,sp0)
        if not rem.is_zero: break
        r=qq;k+=1
    r=sp.Poly(sp.Poly(r,l).clear_denoms()[1],l).primitive()[1]
    sq=r.sqf_part()
    cf=[int(c) for c in reversed(sq.all_coeffs())]
    sols=[]
    ev=lambda p,z: sum((q2a(c)*z**i for i,c in enumerate(reversed(sp.Poly(p,l).all_coeffs()))),arb(0))
    for z,m in fmpz_poly(cf).complex_roots():
        if not z.imag==0: continue
        L=z.real
        den=ev(lin.nth(1),L)
        if den.contains(0): print('linear subresultant vanishes');continue
        N=-ev(lin.nth(0),L)/den
        if not(L>0 and N>0):
            if L<0 or N<0: continue
            raise Exception('sign undecided')
        T=1+L+N; A=q2a(a2).sqrt()
        X=A*(q2a(b)+L-N)/T; Y=q2a(C)/T
        # back substitution and determinant from the ORIGINAL map
        dp=(X-A)**2+Y**2+1; dm=(X+A)**2+Y**2+1; W=q2a(w)
        ex=X+W*(X-A)/dp+W*(X+A)/dm-A*q2a(b); ey=Y+W*Y/dp+W*Y/dm-q2a(C)
        assert ex.contains(0) and ey.contains(0) and ex.rad()<1e-20
        xx=1+sum(W*(d-2*e*e)/d**2 for d,e in((dp,X-A),(dm,X+A)))
        yy=1+sum(W*(d-2*Y*Y)/d**2 for d in(dp,dm))
        xy=-sum(2*W*e*Y/d**2 for d,e in((dp,X-A),(dm,X+A)))
        J=xx*yy-xy*xy
        sols.append((X,Y,J,m))
    if verbose: print('resultant after removing',k,'spurious factor(s): degree',r.degree(),'squarefree',r.is_sqf,'real roots',r.count_roots(),'admissible images',len(sols))
    return sols,r
def F(X,Y,a=3,w=39):
    dp=(X-a)**2+Y**2+1; dm=(X+a)**2+Y**2+1
    return X+w*(X-a)/dp+w*(X+a)/dm, Y+w*Y/dp+w*Y/dm
def DF(X,Y,a=3,w=39):
    dp=(X-a)**2+Y**2+1; dm=(X+a)**2+Y**2+1
    xx=1+sum(w*(1/d-2*e**2/d**2) for d,e in((dp,X-a),(dm,X+a)))
    yy=1+sum(w*(1/d-2*Y**2/d**2) for d in(dp,dm))
    xy=-sum(2*w*e*Y/d**2 for d,e in((dp,X-a),(dm,X+a)))
    return xx,xy,yy
def ball(m,r): return arb(m,r)
def bnb():
    flint.ctx.prec=80
    b1,b2=arb(2),arb(323)/20
    # |F(z)-z|<=39(1/2+1/2)=39 so every image has |z|<=|beta|+39<56
    stack=[(0.0,0.0,56.0)]; found=[]; cnt=0
    while stack:
        X,Y,r=stack.pop(); cnt+=1
        bx,by=ball(X,r),ball(Y,r)
        fx,fy=F(bx,by)
        if not((fx-b1).contains(0) and (fy-b2).contains(0)): continue
        xx,xy,yy=DF(bx,by)
        # mean value form exclusion
        mx,my=arb(X),arb(Y); gx,gy=F(mx,my); hx,hy=bx-mx,by-my
        if not((gx+xx*hx+xy*hy-b1).contains(0) and (gy+xy*hx+yy*hy-b2).contains(0)): continue
        if r<0.2:
            # Krawczyk on an inflated box: existence+uniqueness in it
            R=2*r; Bx,By=ball(X,R),ball(Y,R)
            xx,xy,yy=DF(Bx,By); a,c,d=[arb(v.mid()) for v in DF(mx,my)]
            det=a*d-c*c
            if not det.contains(0):
                i11,i12,i22=d/det,-c/det,a/det
                e11=1-(i11*xx+i12*xy); e12=-(i11*xy+i12*yy)
                e21=-(i12*xx+i22*xy); e22=1-(i12*xy+i22*yy)
                kx=mx-(i11*(gx-b1)+i12*(gy-b2))+e11*(Bx-mx)+e12*(By-my)
                ky=my-(i12*(gx-b1)+i22*(gy-b2))+e21*(Bx-mx)+e22*(By-my)
                if Bx.contains_interior(kx) and By.contains_interior(ky):
                    found.append((kx,ky)); continue
        if r<1e-9: raise Exception('undecided box %r'%((X,Y,r),))
        for sx in(-.5,.5):
            for sy in(-.5,.5): stack.append((X+sx*r,Y+sy*r,r/2))
    # merge duplicates: overlapping enclosures -> refine by Newton to separate
    pts=[]
    for kx,ky in found:
        u,v=arb(kx.mid()),arb(ky.mid())
        for _ in range(8):
            gx,gy=F(u,v); a,c,d=DF(u,v); D=a*d-c*c
            u,v=arb((u-(d*(gx-b1)-c*(gy-b2))/D).mid()),arb((v-(a*(gy-b2)-c*(gx-b1))/D).mid())
        if all(abs(float(u-p))+abs(float(v-q))>1e-6 for p,q in pts): pts.append((u,v))
    print('interval search: boxes',cnt,'certified boxes',len(found),'distinct images',len(pts))
    return pts
if __name__=='__main__':
    s,r=exact(9,39,sp.Rational(2,3),sp.Rational(323,20))
    for X,Y,J,m in sorted(s,key=lambda q:float(q[0])):
        print('x=%.10f y=%.10f det=%.6g mu=%.4g det nonzero %s'%(float(X),float(Y),float(J),1/abs(float(J)),not J.contains(0)))
    p=bnb()
    for u,v in sorted(p,key=lambda q:float(q[0])): print('   %.10f %.10f'%(float(u),float(v)))
