"""Independent recomputation (sympy, Sturm root counting; no code shared with check.py)."""
import sympy as sp
t,l,s,q,p=sp.symbols('t l s q p')
R=sp.Rational
S={5:1,2:16,-1:10,-3:9}
FS=sum(sp.Integer(m)/(t-x) for x,m in S.items())
print("moments",[sum(m*x**j for x,m in S.items()) for j in range(7)])
A=lambda F41: R(35,48)/(F41-R(1,36))
AS=A(FS.subs(t,41)); print("A_S",AS,sp.N(AS,20)); assert AS==R(7007,8196)
def pos(expr,name,lo=41):
    n,d=sp.fraction(sp.together(expr)); n=sp.Poly(n,t); d=sp.Poly(d,t)
    # no real root on [41,inf) for either, and positive at 41
    assert n.count_roots(lo,None)==0 and d.count_roots(lo,None)==0,name
    v=expr.subs(t,lo); assert v>0,name
    print("ok %-28s margin at t=41: %s"%(name,sp.N(v,5)))
pos(R(36)/t+212/(t**2*(t+7))-FS,"e>=32")
for e in range(4,32,4):
    pos(R(36)/t+(180+e)/t**3-6*R(e,4)*(5+R(e,2))/t**4-FS,"e=%d"%e)
pos(R(36)/t+180/t**3+6/t**4+1620/t**5-FS,"triangle")
G=R(36)/t+180/t**3+(1620+8*q)/t**5+(1080-40*q)/t**6+(18*(1620+8*q)-81*180+6400)/(t**6*(t+5))
pos(G.subs(q,2)-FS,"q=2"); pos(sp.diff(G,q),"slope in q")
def gauss(nodes,mom):
    P=sp.prod([(l-a)**2 for a in nodes]); Pt=P.subs(l,t)
    Q=sp.Poly(sp.cancel((Pt-P)/(t-l)),l)
    assert Q.degree()==5 and Q.LC()==1
    return sum(c*mom[k[0]] for k,c in Q.terms())/Pt
mom=lambda q,p:[35,-5,155,-125,1620+8*q-625,10*p-3125]
for pp in (106,107,111):
    try: pos(gauss([R(-7,2),R(-5,3),R(35,18)],mom(1,pp))+1/(t-5)-FS,"q=1,p=%d"%pp)
    except AssertionError as x: print("fails (expected below 107):",x)
c=A(gauss([R(-31,9),R(-13,8),R(68,35)],mom(0,117)).subs(t,41)+R(1,36))
print("ceiling",sp.N(c,16),c<=R(85492928453,10**11),"excess",sp.N(R(85492928453,10**11)-AS,6))
# best possible with these six moments: 3-point Gauss rule for moments
import mpmath as mp
mp.mp.dps=40
m=mom(0,117)
H=sp.Matrix(3,3,lambda i,j:m[i+j]); r=-sp.Matrix(3,1,lambda i,_:m[i+3]); cf=H.LUsolve(r)
rts=[sp.N(x,30) for x in sp.Poly(l**3+cf[2]*l**2+cf[1]*l+cf[0],l).nroots(n=30)]
print("gauss nodes",rts, "optimal ceiling",sp.N(A(sp.nsimplify(0)+gauss([R(str(x)) for x in rts],m).subs(t,41)+R(1,36)),16))
h=sp.expand((l-2)**2*(l+1)**2*(l+3)); g=sp.expand((l-2)*(l+1)**2*(l+3)**2)
for f in (h,g):
    P=sp.Poly(f,l); print("sum",sp.factor(sum(cc*mom(0,p)[k[0]] for k,cc in P.terms())))
print(sp.expand((l-2)*(l+1)*(l+3)))
