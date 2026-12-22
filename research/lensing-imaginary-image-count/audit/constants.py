"""second-order constants quoted in PROOF section 6, checked on exact critical values"""
import ref_trace; from ref_trace import *
mp.dps=70
from named_lenses import T
D={L.name:L for L,_ in T}
def vs(nm,b,p):
    L=D[nm]; S=[s for s in L.saddles(mpf(b)) if im(s)<0 and abs(im(s))>1e-30 and abs(s-p)<.3]
    return sorted([L.g(s,mpf(b)) for s in S],key=re)
i=mpc(0,1)
for b in (mpf(10)**8,mpf(10)**12):
    e=1/b
    a=vs('b=2 k=1',b,-i); c=vs('b=2 k=1',b,-2*i)
    print('3/8 shift: left',mp.nstr((re(c[0])-re(a[0]))/e,10),'right',mp.nstr((re(c[1])-re(a[1]))/e,10))
    v=vs('-2z/(1+z2)',b,-i); print('vertical split / t^3 (claim 2):',mp.nstr((re(v[1])-re(v[0]))/e**mpf(1.5),10))
    for nm,p,cl in (('4/((1+z2)(4+z2)) k=1',-i,mpf(4)/3),('4/((1+z2)(4+z2)) k=1',-2*i,mpf(2)/3)):
        v=vs(nm,b,p); print('c_p^2',mp.nstr(((re(v[1])-re(v[0]))/2)**2/e,10),'claim',mp.nstr(cl,10))
    w=vs('1/U2 k=1',b,-i); x=sorted(w,key=im); r=[z for z in w if re(z)>0]; r.sort(key=im)
    print('1/U^2: Re(top right)-Re(bottom right) over t^2:',mp.nstr((re(r[1])-re(r[0]))/e**(mpf(2)/3),8),'predicted 2*(1/4)*Im(u)/|u|^2 =',mp.nstr(mpf(1)/2*sin(pi/3)/(mpf(1)/2)**(mpf(1)/3),8))
