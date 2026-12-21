"""Independent count of the critical curves, by exact slicing of the plane.
Does not use the (u,D) change of variables of proof.md. Needs python-flint, sympy.
N(x,t) = numerator of det DF, t = y^2, for h=1, core 1, centres (+-3,0), strengths 39.
Real roots are isolated with sympy's exact (rational) isolation / Sturm counting."""
import sympy as sp
from sympy import Rational as R
x,y,t=sp.symbols('x y t')
w,a=39,3
def build(w,a):
    dp=(x-a)**2+y**2+1; dm=(x+a)**2+y**2+1
    X=x+w*(x-a)/dp+w*(x+a)/dm; Y=y+w*y/dp+w*y/dm
    det=sp.together(X.diff(x)*Y.diff(y)-X.diff(y)*Y.diff(x))
    n,d=sp.fraction(sp.cancel(det))
    n=sp.Poly(sp.expand(n),x,y); d=sp.Poly(sp.expand(d),x,y)
    # denominator must be a positive constant times a product of the softened distances
    k,fac=sp.factor_list(d.as_expr())
    assert k>0 and all(any(sp.Poly(f,x,y).monic()==sp.Poly(e,x,y).monic() for e in (dp,dm)) for f,_ in fac),fac
    assert all(m[1]%2==0 for m in n.monoms())
    return sp.Poly({(m[0],m[1]//2):c for m,c in n.terms()},x,t)
def pos(p):      # number of distinct roots t>0 (Sturm)
    p=sp.Poly(p,t); return p.sqf_part().count_roots(0,None)-(1 if p.eval(0)==0 else 0)
if __name__=='__main__':
    N=build(w,a)
    print('N degree in x,t',N.degree(x),N.degree(t),' leading coeff in t:',sp.Poly(N.as_expr(),t).LC())
    N0=sp.Poly(N.as_expr().subs(t,0),x)
    print('axis roots (t=0):',[tuple(map(float,i[0])) for i in N0.sqf_part().intervals(eps=R(1,10**6))],'squarefree',N0.is_sqf)
    disc=sp.Poly(sp.discriminant(N.as_expr(),t),x)
    lst=sp.factor_list(disc.as_expr())[1]
    cuts=[]
    for f,m in lst:
        r=sp.Poly(f,x).intervals(eps=R(1,10**8))
        print('  disc factor deg',sp.degree(f,x),'mult',m,'real roots',[float(i[0][0]) for i in r])
        cuts+= [i[0] for i in r]
    cuts+=[i[0] for i in N0.sqf_part().intervals(eps=R(1,10**8))]
    cuts=sorted(set(cuts))
    for p,q in zip(cuts,cuts[1:]): assert p[1]<=q[0]
    samples=[cuts[0][0]-1]+[(p[1]+q[0])/2 for p,q in zip(cuts,cuts[1:])]+[cuts[-1][1]+1]
    for i,s in enumerate(samples):
        p=sp.Poly(N.as_expr().subs(x,s),t)
        rr=[float(z[0][0]) for z in p.sqf_part().intervals(eps=R(1,10**6)) if z[0][1]>0]
        print('x=%.5f'%float(s),'positive t roots:',pos(p),['%.4f'%z for z in rr])
        if i<len(cuts):
            c=cuts[i]; print('   --- event x in [%.8f,%.8f]'%tuple(map(float,c)))
    # Where do the double t-roots sit at each discriminant event? (rigorous balls via flint)
    import flint
    from flint import fmpq_poly,fmpq
    # exact alternative: common zeros N=N_t=0 sorted by t, by eliminating x^2
    z=sp.symbols('z')
    M=sp.Poly({(m[0]//2,m[1]):c for m,c in N.terms()},z,t)   # N is even in x
    res=sp.Poly(sp.resultant(M.as_expr(),M.as_expr().diff(t),z),t)
    print('t-coordinates (exact isolation) of real t with a common zero, any complex x:')
    for f,m in sp.factor_list(res.as_expr())[1]:
        print('  deg',sp.degree(f,t),'mult',m,[round(float(i[0][0]),6) for i in sp.Poly(f,t).intervals(eps=R(1,10**6))])
    for c in ('-13.11008022','-1.14163792','-0.63847933','0'):
        p=sp.Poly(N.as_expr().subs(x,R(c)),t)
        q=fmpq_poly([fmpq(int(k.p),int(k.q)) for k in reversed(p.all_coeffs())])
        nz=q*q.denom(); flint.ctx.prec=200
        from flint import fmpz_poly
        print(c,[str(r[0].real.mid())[:9]+('' if r[0].imag==0 else '%+.4fi'%float(r[0].imag.mid())) for r in fmpz_poly([int(nz[i].p) for i in range(7)]).complex_roots()])
