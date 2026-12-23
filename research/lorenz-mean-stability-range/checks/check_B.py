"""Exact check of Theorem B (rational arithmetic only, no floating point): cells 1 to 4 of proof.md, about 1.5 minutes.

Step 1  L is the derivative along the flow in X, D=Y-X, W=1-Z.  With V from V_coeffs.txt,
        Lambda*phi^2 - Theta*phi'^2 - L V - S  is a combination of four parameter polynomials C1..C4 (they are read off).
Step 2  For each case the explicit kappa, mu, R are inserted; C1, C2 are linear in (H,p) and give H, p;
        C3 gives Lambda, C4 gives Theta.  All residual coefficients are then checked to be 0 in Q(b,n,x).
Step 3  The sign conditions become polynomial inequalities in (b,m,x), n=(b+1)m, proved by nonnegative coefficients
        after substitutions v=lo+t (half-line) or v=lo+(hi-lo)/(1+t), t>=0, with subdivision.
Wrong inputs, which must all fail:  check_B.py V  (altered V),  check_B.py R  (sign of R),  check_B.py big  (cells too large).
"""
import sys, time, os
from fractions import Fraction as F
from sympy import symbols, expand, diff, Poly, Rational, together, fraction, factor, factor_list, cancel, sympify, Integer, QQ, ring, div
here=os.path.dirname(os.path.abspath(__file__))
X,D,W=symbols('X D W'); names=dict(s=symbols('s'),b=symbols('b'),q=symbols('q'),k=symbols('k'),mu=symbols('mu'),H=symbols('H'),P=symbols('P'),R=symbols('R'),La=symbols('La'),Th=symbols('Th'),X=X,D=D,W=W)
s,b,q,k,mu,H,P,R,La,Th=[names[t] for t in 's b q k mu H P R La Th'.split()]
n,x,m,p=symbols('n x m p')
tamper=sys.argv[1] if len(sys.argv)>1 else ''
# ---- step 1
u=X**2-1; phi=u+2*s/b*W; d=2*s-b
def Lie(f): return diff(f,X)*s*D+diff(f,D)*(q*X*W-(s+1)*D)-diff(f,W)*b*(u+X*D+W)
# these are the scaled Lorenz equations:  X'=s(Y-X), Y'=(q+1)X-Y-qXZ, Z'=b(XY-Z)
Y,Z=X+D,1-W
assert expand(s*(Y-X)-s*D)==0 and expand((q+1)*X-Y-q*X*Z-s*D-(q*X*W-(s+1)*D))==0 and expand(-b*(X*Y-Z)+b*(u+X*D+W))==0
p1=expand(Lie(phi)); p2=expand(Lie(p1)); assert expand(p1+2*s*(u+W))==0
F0=p2+k*p1+mu*phi
S=F0**2+2*d*b*F0*(P*W**2+R*D**2)+H*d**2*(q*W**2+b*D**2)*(q*W**2+D**2)
S2=(F0+d*b*(P*W**2+R*D**2))**2+d**2*((H*q**2-b**2*P**2)*W**4+((b+1)*q*H-2*b**2*P*R)*W**2*D**2+b*(H-b*R**2)*D**4)
assert expand(S-S2)==0
V=0
for line in open(os.path.join(here,'V_coeffs.txt')):
    if line.startswith('#'): continue
    a,c=line.split(' : '); V+=sympify(a,names)*sympify(c,names)
if tamper=='V': V+=X**2/1000
res=Poly(expand(La*phi**2-Th*p1**2-S-Lie(V)),X,D,W).as_dict()
C={key:factor(e) for key,e in res.items() if expand(e)!=0}
print('step 1: nonzero residual coefficients at monomials',sorted(C)); 
# ---- step 3 tools
def sub_box(c,box):
    """c: dict exps->Fraction. returns coefficients in t>=0 after v=lo+t or v=lo+(hi-lo)/(1+t) (cleared)"""
    for ax,(lo,hi) in enumerate(box):
        deg=max(e[ax] for e in c); rows={}
        for e,v in c.items(): rows.setdefault(e[:ax]+e[ax+1:],{})[e[ax]]=v
        out={}
        for e,r in rows.items():
            # Horner in the variable, polynomials in t as lists; homogenised degree `deg`
            if hi is None: num,den=[lo,F(1)],[F(1)]
            else: num,den=[hi,lo],[F(1),F(1)]
            acc=[F(0)]; dp=[F(1)]
            for i in range(deg,-1,-1):       # acc = acc*num + r_i*den^(deg-i)
                acc=mul(acc,num); acc=add(acc,[r.get(i,F(0))*w for w in dp]); dp=mul(dp,den)
            for j,w in enumerate(acc):
                if w: out[e[:ax]+(j,)+e[ax:]]=w
        c=out
    return c
def mul(a,c):
    r=[F(0)]*(len(a)+len(c)-1)
    for i,v in enumerate(a):
        if v:
            for j,w in enumerate(c): r[i+j]+=v*w
    return r
def add(a,c):
    r=[F(0)]*max(len(a),len(c))
    for i,v in enumerate(a): r[i]+=v
    for i,v in enumerate(c): r[i]+=v
    return r
def nonneg(c,box,depth=0,cnt=None):
    cnt=cnt if cnt is not None else [0]; cnt[0]+=1
    t=sub_box(c,box)
    # nonnegative coefficients and a positive constant term: strictly positive for all t>=0,
    # i.e. on the box without its lower faces (lower face included in a half-line variable)
    if min(t.values())>=0 and t.get((0,)*len(box),0)>0: return True,cnt[0]
    if depth>12 or cnt[0]>1500: return False,cnt[0]
    wid=[(4/(1+float(lo)) if hi is None else float(hi-lo)) for lo,hi in box]; ax=wid.index(max(wid)); lo,hi=box[ax]
    mid=(lo+hi)/2 if hi is not None else max(2*lo,F(1))
    for part in ((lo,mid),(mid,hi)):
        bb=list(box); bb[ax]=part
        ok,_=nonneg(c,bb,depth+1,cnt)
        if not ok: return False,cnt[0]
    return True,cnt[0]
def signed(expr,box,pt):
    """prove that expr(b,m,x) has a constant strict sign for (b,m,x) in the box minus its lower faces; returns the sign"""
    tot=1; info=[]; const,fl=factor_list(expand(expr)); tot=1 if const>0 else -1
    for g,i in fl:
        v=g.subs(pt); sg=1 if v>0 else -1
        po=Poly(sg*g,b,m,x); c={e:F(int(w.p),int(w.q)) for e,w in po.terms()}
        ok,cn=nonneg(c,box); info.append((len(c),cn))
        if not ok: return 0,info
        if i%2: tot*=sg
    return tot,info
# ---- step 2 and 3
def case(name,kap,mufac,Rex,boxes):
    sg=b+1+n; qH=(sg+1)*(sg+b+1)/n; om2=2*sg*b*(sg+1)/n; Q=qH*x
    assert cancel(om2-b*(qH+1+sg))==0                                   # omega_H^2 = beta (r_H + sigma)
    base={s:sg,q:Q,k:kap.subs(s,sg),mu:om2*mufac,R:Rex}
    ks=sorted(C); lin=[c for c in ks if not C[c].has(La) and not C[c].has(Th)]; hl=[c for c in ks if C[c].has(La) and not C[c].has(Th)]; hT=[c for c in ks if C[c].has(Th)]
    # Theta enters only through V; La through (0,0,1)
    LaE=mu**2+2*b**2*mu*P+H*b**2*q**2; assert all(expand(cancel(C[c].subs(La,LaE)))==0 for c in hl)
    rem={c:expand(C[c].subs(La,LaE)) for c in ks if c not in hl}
    return base,rem,LaE,Q,qH,om2,sg
allok=True
def run(name,kap,mufac,Rex,boxes):
    global allok
    t0=time.time(); base,rem,LaE,Q,qH,om2,sg=case(name,kap,mufac,Rex,boxes)
    # Theta: solve from V? it is a free symbol of V_coeffs only if present in the residual
    eqs={c:Poly(fraction(together(e.subs(P,p*q).subs(base)))[0],H,p,Th) for c,e in rem.items()}
    noT=[e for e in eqs.values() if e.degree(Th)<=0]; wT=[e for e in eqs.values() if e.degree(Th)>0]
    e1,e3=noT[0],noT[-1] if len(noT)>1 else None
    if e3 is None or e1 is e3: raise SystemExit('need two Theta-free equations, have %d'%len(noT))
    co=lambda e:[factor(e.coeff_monomial(t)) for t in (H,p,1)]
    a1,a3=co(e1),co(e3); det=factor(a1[0]*a3[1]-a1[1]*a3[0])
    h=factor((a1[1]*a3[2]-a1[2]*a3[1])/det); pp=factor((a3[0]*a1[2]-a1[0]*a3[2])/det)
    LaV=factor(together(LaE.subs(P,p*q).subs(base).subs({H:h,p:pp})))
    ThV=ThetaOf(rem,base,h,pp)
    for c,e in rem.items():
        r=cancel(together(e.subs(P,p*q).subs(base).subs({H:h,p:pp,Th:ThV}))); assert r==0,(name,c)
    conds={'H>0':h,'H-b^2p^2>0':factor(h-b**2*pp**2),'H-bR^2>0':factor(h-b*Rex**2),'(om2*Theta-Lambda)/(1-x)>0':factor(cancel((om2*ThV-LaV)/(1-x)))}
    assert cancel((om2*ThV-LaV).subs(x,1))==0
    print(name,'step 2: identity holds in Q(b,n,x)  %.0fs'%(time.time()-t0),flush=True)
    for bx in boxes:
        box=[bx[0],(F(0),bx[1]),(F(0),F(1))]; pt={b:(Rational(bx[0][0].numerator,bx[0][0].denominator)+1),m:Rational(1,3),x:Rational(1,2)}
        res=[]
        for lab,e in conds.items():
            nu,de=fraction(together(e.subs(n,(b+1)*m))); s1,i1=signed(nu,box,pt); s2,i2=signed(de,box,pt); res.append((lab,s1*s2>0,max([t[0] for t in i1+i2]),sum(t[1] for t in i1+i2)))
        allok=allok and all(r[1] for r in res)
        print('  b in (%s,%s], 0<n<=%s(b+1), 0<x<=1:'%(bx[0][0],bx[0][1] or 'inf',bx[1]),'PROVED' if all(r[1] for r in res) else 'FAILED',[(r[0],r[1],'terms %d'%r[2],'boxes %d'%r[3]) for r in res],flush=True)
def ThetaOf(rem,base,h,pp):
    for c,e in rem.items():
        if e.has(Th):
            po=Poly(e,Th); assert po.degree()==1
            return factor(together((-po.coeff_monomial(1)/po.coeff_monomial(Th)).subs(P,p*q).subs(base).subs({H:h,p:pp})))
    raise SystemExit('no Theta equation')
R0=-2*n/(b*(b+6)) if tamper!='R' else 2*n/(b*(b+6))
f=lambda a,c=1:F(a,c)
# lower ends for b are slightly below those in the theorem (1/10, 1/5, 1/3, 1), so the theorem's closed ranges are covered
A=[((f(1,11),None),f(1)),((f(1,6),None),f(7,5)),((f(3,10),f(40)),f(2))]; B=[((f(9,10),f(4)),f(12))]
if tamper=='big': A=[((f(1,5),None),f(3,2))]; B=[((f(1),f(4)),f(13))]
run('case I  (kappa=2s(x-1), mu=om2(3-x)/2)',2*s*(x-1),(3-x)/2,R0,A)
run('case II (kappa=0, mu=om2(2-x))',Integer(0)*s,2-x,R0,B)
print('ALL PROVED' if allok else 'NOT PROVED'); sys.exit(0 if allok else 1)
