"""Referee: positivity by Bernstein coefficients in own coordinates (b=b0/w for unbounded b), exact integers, de Casteljau subdivision.
Closed boxes [0,1]^3 joined on common faces -> no gaps.  Reports the smallest corner/coefficient information."""
import sys,time
from fractions import Fraction as F
from math import comb,lcm
from sympy import *
from polys import *
def tens(poly,maps):
    """poly: dict (i,j,l)->int in (b,m,x); maps per axis: ('aff',lo,hi) or ('inv',lo). returns power coefs in t in[0,1]^3, degs"""
    c={e:F(v) for e,v in poly.items()}
    for ax,mp in enumerate(maps):
        dg=max(e[ax] for e in c); new={}
        rows={}
        for e,v in c.items(): rows.setdefault(e[:ax]+e[ax+1:],{})[e[ax]]=v
        for r,co in rows.items():
            for i,v in co.items():
                if mp[0]=='inv': new[r[:ax]+(dg-i,)+r[ax:]]=new.get(r[:ax]+(dg-i,)+r[ax:],0)+v*mp[1]**i   # multiplied by w^dg
                else:
                    lo,hi=mp[1],mp[2]
                    for j in range(i+1):
                        t=v*comb(i,j)*lo**(i-j)*(hi-lo)**j
                        if t: kx=r[:ax]+(j,)+r[ax:]; new[kx]=new.get(kx,0)+t
        c={e:v for e,v in new.items() if v}
    return c
def bern(c):
    dg=[max(e[a] for e in c) for a in range(3)]
    import numpy as np
    A=np.zeros([g+1 for g in dg],dtype=object); A[:]=0
    L=1
    for v in c.values(): L=lcm(L,v.denominator)
    scale=1
    for g in dg:
        for i in range(g+1): scale=lcm(scale,comb(g,i))
    for e,v in c.items(): A[e]=int(v*L)*scale**3
    for ax,g in enumerate(dg):
        A=np.moveaxis(A,ax,0); B=A.copy()
        for i in range(g+1):
            t=0
            for j in range(i+1): t=t+A[j]*comb(i,j)*(scale//comb(g,j))
            B[i]=t
        A=np.moveaxis(B,0,ax)
    # reduce gcd
    from math import gcd
    g_=0
    for v in A.flat: g_=gcd(g_,int(v))
    return A//g_ if g_>1 else A
def split(A,ax):
    import numpy as np
    A=np.moveaxis(A,ax,0); g=A.shape[0]-1; lo=A.copy(); hi=A.copy(); cur=A.copy()
    for lev in range(g+1):
        lo[lev]=cur[0]*2**(g-lev); hi[g-lev]=cur[g-lev]*2**(g-lev)
        if lev<g: cur=cur[:-1]+cur[1:]
    return np.moveaxis(lo,0,ax),np.moveaxis(hi,0,ax)
def prove(A,dep=0,st=None,maxd=30,lim=6000):
    """strictly positive on the box minus lower faces t_i=0, by: all coefs>=0 and top corner>0. st counts boxes and closed-strict"""
    st[0]+=1
    mn=min(A.flat)
    if mn>=0 and A[-1,-1,-1]>0:
        if mn==0: st[1]+=1
        return True
    if A[-1,-1,-1]<=0: st[2]='top corner %s'%('zero' if A[-1,-1,-1]==0 else 'NEGATIVE'); return False
    if dep>=maxd or st[0]>lim: st[2]='depth/limit'; return False
    # split the axis with the largest variation of coefficients
    import numpy as np
    B=np.array([[ [float(Fraction_(v,A[-1,-1,-1])) for v in r] for r in s_] for s_ in A]); var=[np.abs(np.diff(B,axis=a)).max()*max(B.shape[a]-1,0) if B.shape[a]>1 else -1 for a in range(3)]
    ax=int(np.argmax(var))
    # lower faces of the upper half are upper faces of the lower half -> joined
    lo,hi=split(A,ax)
    return prove(lo,dep+1,st,maxd,lim) and prove(hi,dep+1,st,maxd,lim)
Fraction_=F
def positive(expr,maps,verbose=False):
    nu,de=fraction(together(expr)); con,fl=factor_list(expand(nu)); con2,fl2=factor_list(expand(de))
    chk=con/con2
    for f_,i in fl: chk*=f_**i
    for f_,i in fl2: chk/=f_**i
    assert cancel(chk-expr)==0
    sign=1 if con*con2>0 else -1; info=[0,0,None,0]
    fs={}
    for f_,i in fl+fl2: fs[f_]=fs.get(f_,0)+i
    for f_,i in fs.items():
        po=Poly(f_,b,m,x).as_dict(); po={e:int(v) for e,v in po.items()}
        A=bern(tens(po,maps)); sg=1 if A[-1,-1,-1]>0 else -1
        st=[0,0,None]
        # a factor of even power still has to be nonzero in a denominator / positive in a numerator
        ok=prove(A*sg,0,st); info[0]+=st[0]; info[1]+=st[1]; info[3]=max(info[3],len(po))
        if not ok: return False,(st[2],str(f_)[:60],st[0])
        if i%2: sign*=sg
    return sign>0,tuple(info)
def region(lab,cs,maps,keys=('H','H-b2p2','H-bR2','G')):
    allok=True
    for ke in keys:
        t0=time.time(); ok,inf=positive(cs[ke],maps); allok&=ok
        print('  %-26s %-7s %s  boxes=%s touching-zero=%s maxterms=%s  %.1fs'%(lab,ke,'PROVED' if ok else 'not proved',*( (inf[0],inf[1],inf[3]) if ok else (inf,'','')),time.time()-t0),flush=True)
    return allok
f=lambda a,c=1:F(a,c)
if __name__=='__main__':
    t0=time.time(); I=build(*caseI); II=build(*caseII); print('polynomials built %.0fs'%(time.time()-t0),flush=True)
    for nme,c in (('I',I),('II',II)):
        print(nme,'gap vanishes at x=1:',c['G'] is not None,'; 1-x still divides G:',cancel(fraction(together(c['G']))[0].subs(x,1))==0)
    U=lambda M:('aff',f(0),M); X01=U(f(1))
    # exactly the theorem's regions (closed at the lower ends of b: use a slightly smaller b0)
    ok=[region('1: b>=1/10,m<=1',I,(('inv',f(1,10)*f(99,100)),U(f(1)),X01)),
     region('2: b>=1/5,m<=7/5',I,(('inv',f(1,5)*f(99,100)),U(f(7,5)),X01)),
     region('3: 1/3..40,m<=2',I,(('aff',f(33,100),f(40)),U(f(2)),X01)),
     region('4: 1..4,m<=12',II,(('aff',f(99,100),f(4)),U(f(12)),X01))]
    print('ALL REGIONS',all(ok))
    print('--- planted errors / false claims')
    bad=build(caseI[0],caseI[1],-caseI[2]); print('sign of R flipped:',region('1',bad,(('inv',f(1,10)),U(f(1)),X01)) )
    bad=build(*caseI,theta_tamper=Rational(1001,1000)); print('Theta*1.001: gap vanishes at x=1?',bad['G'] is not None)
    print('kappa of case II with mu of case I:'); bad=build(caseII[0],caseI[1],caseI[2]); print('  gap vanishes at x=1?',bad['G'] is not None)
    print('case II, m<=13:',region('4',II,(('aff',f(1),f(4)),U(f(13)),X01)))
    print('case I, b>=1/20, m<=1:',region('1',I,(('inv',f(1,20)),U(f(1)),X01)))
