"""Exact check of cells 5 to 16 of Theorem B.  The multipliers were found by two AI referees; the proof method is that of check_B.py
(nonnegative coefficients and a positive constant term after v=lo+t or v=lo+(hi-lo)/(1+t), with subdivision).  Rational arithmetic only.
Nothing is taken from the referees' programs except the rows (range, a, c, rho).
Arguments: none = everything (4 to 10 minutes); ext = cells 14 to 16 only; wide, R, big, mu = wrong inputs, which must fail.

kappa = -2 sigma a (1-x),  mu = omega^2 (1+c(1-x)),  R = rho m / beta,  m = sigma/(beta+1) - 1,  x = (r-1)/(r_H-1).
A box (lo,hi] excludes its lower faces, so the lower end 1/10 is replaced by 99/1000.
"""
import sys, os, time
here=os.path.dirname(os.path.abspath(__file__)); arg=sys.argv[1] if len(sys.argv)>1 else ''
src=open(os.path.join(here,'check_B.py')).read(); cut=src.index('def run(name'); cut2=src.index('def ThetaOf'); cut3=src.index('R0=-2*n')
argv=sys.argv; sys.argv=argv[:1]
exec(compile(src[:cut]+src[cut2:cut3],'check_B.py(part)','exec'))      # definitions and step 1 only
sys.argv=argv
from sympy import Rational as Q
f=lambda a,c=1:F(a,c); lo10=f(99,1000)
draft=-2*(b+1)/(b+6); mid=-(Q(38,100)+Q(166,1000)*b)
#        beta-range (lo,hi]      m-range (lo,hi]     a        c        rho
cells=[((lo10,f(1,4)),      (f(0),f(7,5)),    Q(1,2),  Q(1),    draft),
       ((lo10,f(3,20)),     (f(7,5),f(15)),   Q(1,2),  Q(3),    mid),
       ((f(3,20),f(1,3)),   (f(7,5),f(15)),   Q(1,2),  Q(5,2),  mid),
       ((f(1,3),f(8,3)),    (f(7,5),f(15)),   Q(0),    Q(2),    mid),
       ((f(8,3),f(8,3)),    (f(0),f(169,11)), Q(0),    Q(1),    Q(-816,1000)),
       ((f(38),f(75)),      (f(0),f(2)),      -Q(1,2), -Q(3,4), -Q(5,2)),
       ((f(70),f(190)),     (f(0),f(2)),      -Q(1,2), -Q(3,4), -Q(6)),
       ((f(188),f(307)),    (f(0),f(2)),      -Q(1,2), -Q(3,4), -Q(10)),
       ((f(306),f(500)),    (f(0),f(2)),      -Q(1,2), -Q(3,4), -Q(29,2)),
       ((f(599,100),f(10)), (f(0),f(7)),      Q(1,2),  Q(0),    -(Q(3,4)+b/10)),
       ((f(10),f(20)),      (f(0),f(5)),      Q(1,2),  Q(0),    -(Q(3,4)+b/10)),
       ((f(20),f(40)),      (f(0),f(4)),      Q(1,2),  Q(0),    -(1+2*b/25))]
# proved by check_B.py (R as in the first version)
old=[((f(1,11),None),(f(0),f(1))),((f(1,6),None),(f(0),f(7,5))),((f(3,10),f(40)),(f(0),f(2))),((f(9,10),f(4)),(f(0),f(12)))]
if arg=='ext': cells=cells[9:]
if arg=='wide': cells=[((f(599,100),f(10)),(f(0),f(12)))+cells[9][2:]]     # must fail
if arg=='R': cells=[c[:4]+(-c[4],) for c in cells[:1]]
if arg=='big': cells=[cells[4][:1]+((f(0),f(16)),)+cells[4][2:]]                  # beta=8/3, sigma up to 187/3
if arg=='mu': cells=[cells[5][:3]+(Q(1),)+cells[5][4:]]
# ---- coverage of the claimed regions (exact, no gaps)
def covered(point,L): 
    B,M=point
    return any((lo<B or lo==hi==B) and (hi is None or B<=hi) and ml<M<=mh for (lo,hi),(ml,mh) in L)
claims={'a':((f(1,10),None),f(7,5)),'b':((f(1,10),f(500)),f(2)),'c':((f(1,10),f(8,3)),f(15)),'d':((f(1),f(4)),f(12)),'e':((f(8,3),f(8,3)),f(169,11)),
        'f':((f(6),f(10)),f(7)),'g':((f(10),f(20)),f(5)),'h':((f(20),f(40)),f(4))}
def coverage(L):
    # every box is a union of pieces of the grid formed by all end points, so one test per grid point and per open grid interval suffices
    bs=sorted({v for (r,_) in L for v in r if v is not None}|{v for (r,_) in claims.values() for v in r if v is not None}); ms=sorted({v for (_,r) in L for v in r}|{v for _,v in claims.values()})
    def reps(v,top): 
        o=[]
        for i,w in enumerate(v): o+= [w]+([(w+v[i+1])/2] if i+1<len(v) else ([w+1] if top else []))
        return o
    bad=[]
    for nm,((lo,hi),mh) in claims.items():
        cnt=0
        for B in reps(bs,True):
            if B<lo or (hi is not None and B>hi): continue
            for M in reps(ms,False):
                if 0<M<=mh:
                    cnt+=1
                    if not covered((B,M),L): bad.append((nm,B,M))
        print('coverage (%s): %d grid pieces'%(nm,cnt), 'no gap' if not any(t[0]==nm for t in bad) else 'GAP')
    return not bad
ok=True
if not arg:
    ok&=coverage([c[:2] for c in cells]+old)
    if coverage([c[:2] for c in cells[1:]]+old): raise SystemExit('coverage test cannot see a removed cell')
    print('(second coverage run: cell 1 removed on purpose, gap found as it should be)')
# ---- the cells
sg=b+1+n; qH=(sg+1)*(sg+b+1)/n; om2=2*sg*b*(sg+1)/n; QQx=qH*x
for (br,mr,a,c,rho) in cells:
    t0=time.time(); fixed=br[0]==br[1]; Rex=factor(rho*n/((b+1)*b)); base,rem,LaE,_,_,_,_=case('', -2*s*a*(1-x), 1+c*(1-x), Rex, None)
    if fixed: v0={b:Q(br[0].numerator,br[0].denominator)}; sb0=lambda e: e.subs(v0)
    else: sb0=lambda e: e
    ins=lambda e: together(sb0(e.subs(P,p*q).subs(base)))
    noT=[Poly(fraction(ins(e))[0],H,p) for e in rem.values() if not e.has(Th)]; assert len(noT)==2
    co=lambda e:[factor(e.coeff_monomial(t)) for t in (H,p,1)]
    a1,a3=co(noT[0]),co(noT[1]); det=factor(a1[0]*a3[1]-a1[1]*a3[0]); assert det!=0
    h=factor((a1[1]*a3[2]-a1[2]*a3[1])/det); pp=factor((a3[0]*a1[2]-a1[0]*a3[2])/det)
    eT=[e for e in rem.values() if e.has(Th)]; assert len(eT)==1
    po=Poly(eT[0],Th); assert po.degree()==1
    ThV=factor(ins(-po.coeff_monomial(1)/po.coeff_monomial(Th)).subs({H:h,p:pp})); LaV=factor(ins(LaE).subs({H:h,p:pp}))
    for e in rem.values(): assert cancel(together(ins(e).subs({H:h,p:pp,Th:ThV})))==0
    o2=sb0(om2); assert cancel((o2*ThV-LaV).subs(x,1))==0
    conds={'H':h,'H-b^2p^2':factor(h-sb0(b)**2*pp**2),'H-bR^2':factor(h-sb0(b*Rex**2)),'G':factor(cancel((o2*ThV-LaV)/(1-x)))}
    bb=br if not fixed else (f(0),f(1))                                                       # b is absent when fixed
    box=[bb,mr,(f(0),f(1))]; mv=(mr[0]+mr[1])/2; bv=(bb[0]+bb[1])/2
    pt={b:Q(bv.numerator,bv.denominator),m:Q(mv.numerator,mv.denominator),x:Q(1,2)}
    res=[]
    for lab,e in conds.items():
        nu,de=fraction(together(e.subs(n,sb0((b+1)*m)))); s1,i1=signed(nu,box,pt); s2,i2=signed(de,box,pt)
        res.append((lab,s1*s2>0,max(t[0] for t in i1+i2),sum(t[1] for t in i1+i2)))
    good=all(r[1] for r in res); ok&=good
    print('b in (%s,%s], m in (%s,%s], a=%s c=%s rho=%s:'%(br+mr+(a,c,rho)) if not fixed else 'b = 8/3, m in (%s,%s], a=%s c=%s rho=%s:'%(mr+(a,c,rho)),'PROVED' if good else 'FAILED',' '.join('%s:%s(%d terms,%d boxes)'%((r[0],'ok' if r[1] else 'NO')+r[2:]) for r in res),'%.0fs'%(time.time()-t0),flush=True)
print('ALL PROVED' if ok else 'NOT PROVED'); sys.exit(0 if ok else 1)
