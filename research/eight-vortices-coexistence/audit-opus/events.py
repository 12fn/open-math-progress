"""Rigorous point checks at printed enclosures: inertia of S either side of P; sign of H_A-H_S either side of the crossing;
sign of dmu/dsigma on A either side of F (exact rational parameters)."""
import sys; src=open('paths.py').read().split("lo,hi=Fr(lo),Fr(hi)")[0]
env={}
def load(part): 
    sys.argv=['x',part]; e={}; exec(compile(src,'paths','exec'),e); return e
S=load('S-'); AA=load('A+')
def at(E,q,r='1e-13',sym=False,step=Fr(1,200) if 'Fr' in globals() else None):
    from fractions import Fraction as F
    cur,x=E['cur'],E['x']; q=F(q)
    while cur!=q:
        d=q-cur; st=F(1,200); cur=q if abs(d)<=st else cur+(st if d>0 else -st); x,_=E['solve'](x,cur)
    n=len(x); out=E['cell'](E['fun'],x,([E['arb'](0)]*n,E['fa'](q)),0,E['arb'](r)); assert out,(q,'cell'); return out
for q,want in (('3.12520429',0),('3.12520430',1)):
    o=at(S,q,'1e-16'); print('S at',q,'w',o[0][32].str(12),'negative index',S['inertia'](o[0][:34],False))
def en(b): return -sum(((1-sum((b[3*i+k]*b[3*j+k] for k in range(3)),b[0]*0)).log() for i in range(8) for j in range(i)),b[0]*0)/2
# asymmetric arm at fixed mu: use S-type system started from A
from rigorous import *
from fractions import Fraction as F
def atA(q):
    x=AA['x'][:34]; ref=AA['ref']; f=lambda X,p:sysarb(X,p,ref); cur=F(312,100); q=F(q)
    while cur!=q:
        d=q-cur; cur=q if abs(d)<=F(1,400) else cur+(F(1,400) if d>0 else -F(1,400))
        for _ in range(9):
            Fv,J=f(x,AA['fa'](cur)); d2=(mid(mid(arb_mat([[t.mid() for t in r] for r in J])).inv())*col([t.mid() for t in Fv])).entries(); x=[(a-b).mid() for a,b in zip(x,d2)]
    o=cell(f,x,([arb(0)]*34,AA['fa'](q)),0,arb('1e-13')); assert o; return o[0]
for q in ('3.0735530','3.0735535','3.06','3.12'):
    a=atA(q); s=at(S,q)[0]; print('mu',q,'w_A',a[32].str(12),'w_S',s[32].str(12),'H_A-H_S',(en(a)-en(s)).str(8),'index A',inertia(a,False),'S',inertia(s,False))
lo,hi=F('0.2914'),F('0.2922')
for _ in range(34):
    m=(lo+hi)/2; m=F(int(m*10**13),10**13); o=at(AA,m,'1e-15'); s=o[2][34]
    if s>0: hi=m
    elif s<0: lo=m
    else: break
for m in (lo,hi):
    o=at(AA,m,'1e-15'); print('A sigma',float(m),'mu',o[0][34].str(14),'w',o[0][32].str(12),'dmu/dsigma',o[2][34].str(4))
