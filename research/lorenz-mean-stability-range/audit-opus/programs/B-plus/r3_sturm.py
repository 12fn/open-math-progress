"""Referee r3. Positivity on CLOSED cells by a method unlike the author's (Moebius coefficients) and the first referee's (Bernstein):
 1. blow up the corner m=x=0 (charts x=m t and m=x t) and divide by the exact power, so every polynomial to be tested is nonzero on a compact box;
 2. tile the two parameters (b,u); on each closed tile bound each coefficient of g(b,u,v)=sum c_i(b,u) v^i from below by an exact rational
    (Taylor expansion at the centre, remainder bounded by sum of |coefs|), giving L(v)<=g for all v>=0;
 3. Sturm's theorem (exact) shows L>0 on the closed v-interval.
Unbounded b: b=1/w, w in [0,1/b0], numerator multiplied by w^deg. w=0 is included (a bit more than needed)."""
import sys,time
from fractions import Fraction as F
from math import comb
from flint import fmpq,fmpq_mat
from r2_quant import *
def fq(v): return fmpq(v.numerator,v.denominator)
# --- Sturm, coefficient lists of fmpq low->high
def trim(p):
    while p and p[-1]==0: p=p[:-1]
    return p
def ev(p,v):
    a=fmpq(0)
    for c in reversed(p): a=a*v+c
    return a
def rem(a,b):
    a=list(a)
    while len(a)>=len(b):
        q=a[-1]/b[-1]; s=len(a)-len(b)
        for i,c in enumerate(b): a[i+s]-=q*c
        a.pop(); 
        a=trim(a)
        if not a: break
    return a
def roots_in(p,lo,hi):
    """number of distinct real roots in (lo,hi]; needs p(lo)!=0 """
    p=trim(p); assert ev(p,lo)!=0
    ch=[p,trim([i*c for i,c in enumerate(p)][1:])]
    if not ch[1]: return 0
    while True:
        r=rem(ch[-2],ch[-1])
        if not r: break
        ch.append([-c for c in r])
    if len(ch[-1])>1:  # common factor: divide out
        g=ch[-1]; ch=[quo(c,g) for c in ch]
    def var(v):
        s=[e for e in (ev(c,v) for c in ch) if e!=0]; return sum(1 for a,b in zip(s,s[1:]) if (a>0)!=(b>0))
    return var(lo)-var(hi)
def quo(a,b):
    a=list(a); q=[fmpq(0)]*(len(a)-len(b)+1)
    for s in range(len(a)-len(b),-1,-1):
        t=a[s+len(b)-1]/b[-1]; q[s]=t
        for i,c in enumerate(b): a[i+s]-=t*c
    assert all(c==0 for c in a); return q
def pos_on(p,lo,hi):
    if not trim(p): return False
    return ev(p,lo)>0 and roots_in(p,lo,hi)==0
assert roots_in([fmpq(-1),fmpq(0),fmpq(1)],fmpq(0),fmpq(1))==1 and roots_in([fmpq(1),fmpq(-2),fmpq(1)],fmpq(0),fmpq(2))==1 and not pos_on([fmpq(1),fmpq(-4),fmpq(4)],fmpq(0),fmpq(1)) and pos_on([fmpq(1),fmpq(-1),fmpq(1)],fmpq(0),fmpq(1))
def shiftmat(n,c): return fmpq_mat(n+1,n+1,[fmpq(comb(i,j))*(c**(i-j)) if i>=j else fmpq(0) for i in range(n+1) for j in range(n+1)])
class Fail(Exception): pass
def tile(g,box,vint,limit=200000):
    """g: dict (b,u,v)->int, prove g>0 on closed box x closed vint (v>=0). returns number of tiles"""
    db,du,dv=[max(e[i] for e in g) for i in range(3)]
    M=[fmpq_mat(db+1,du+1,[fmpq(int(g.get((i,j,l),0))) for i in range(db+1) for j in range(du+1)]) for l in range(dv+1)]
    st=[box]; cnt=0; vlo,vhi=map(fq,vint)
    while st:
        (b1,b2),(u1,u2)=st.pop(); cnt+=1
        if cnt>limit: raise Fail('limit',float(b1),float(b2),float(u1),float(u2))
        cb,cu=(b1+b2)/2,(u1+u2)/2; hb,hu=(b2-b1)/2,(u2-u1)/2
        SB=shiftmat(db,fq(cb)).transpose(); SU=shiftmat(du,fq(cu)); pb=[fq(hb**i) for i in range(db+1)]; pu=[fq(hu**i) for i in range(du+1)]
        low=[];rb=fmpq(0);ru=fmpq(0); cen=[]
        for A in M:
            T=SB*A*SU; t=[[T[i,j] for j in range(du+1)] for i in range(db+1)]; R=fmpq(0)
            for i in range(db+1):
                for j in range(du+1):
                    if i or j:
                        w=abs(t[i][j])*pb[i]*pu[j]; R+=w
                        if i>0: rb+=w*i
                        if j>0: ru+=w*j
            cen.append(t[0][0]); low.append(t[0][0]-R)
        if pos_on(low,vlo,vhi): continue
        if not pos_on(cen,vlo,vhi): raise Fail('NOT POSITIVE at exact point b=%s u=%s (Sturm)'%(cb,cu),cnt)
        if rb>=ru: st+=[((b1,cb),(u1,u2)),((cb,b2),(u1,u2))]
        else: st+=[((b1,b2),(u1,cu)),((b1,b2),(cu,u2))]
    return cnt
def vanishes(g): return (0,0,0) not in g
def sub3(g,ax):
    """linear blow-up of the corner (0,0,0): coordinate ax stays, the others become ax*(new). returns g/ax^k"""
    k=min(sum(e) for e in g); h={}
    for e,c in g.items(): t=list(e); t[ax]=sum(e)-k; h[tuple(t)]=c
    return h
def perm(g,p): return {tuple(e[i] for i in p):c for e,c in g.items()}
def tile3(g,box,delta):
    """g(w,u,t)>0 on box [0,w2]x[0,u2]x[0,t2] minus the corner (0,0,0), which is blown up once if g vanishes there"""
    (w2,u2,t2)=box; O=F(0); I=(F(0),F(1))
    if not vanishes(g): return tile(g,((O,w2),(O,u2)),(O,t2))
    n=tile(g,((delta,w2),(O,u2)),(O,t2))+tile(g,((O,delta),(delta,u2)),(O,t2))+tile(g,((O,delta),(O,delta)),(delta,t2))
    n+=tile(sub3(g,0),((O,delta),I),I)+tile(sub3(g,1),(I,(O,delta)),I)
    n+=tile(perm(sub3(g,2),(2,0,1)),((O,delta),I),I)
    return n
def unbounded(g,w2,m2,delta):
    """g(w,m,x), w=1/b in [0,w2], m in [0,m2], x in [0,1]; only points with m,x>0 are claimed. Charts x=m t, m=x t."""
    if any(e[1]==0 and e[2]==0 for e in g): return tile3(g,(w2,m2,F(1)),delta)
    k=min(e[1]+e[2] for e in g); O=F(0)
    A={(e[0],e[1]+e[2]-k,e[2]):c for e,c in g.items()}; C={(e[0],e[1]+e[2]-k,e[1]):c for e,c in g.items()}
    n=tile3(A,(w2,delta,F(1)),delta)+tile3(C,(w2,delta,F(1)),delta)
    # rest: (m<=delta, x>=delta) and (m>=delta)
    n+=tile(g,((O,w2),(O,delta)),(delta,F(1)))+tile(g,((O,w2),(delta,m2)),(O,F(1)))
    return n
def factor_pos(g,br,mr,delta):
    """g dict (b,m,x)->int (sign already fixed). prove g>0 for b in br, m in mr, x in (0,1], (m,x) != (0,0)"""
    (b1,b2),(m1,m2)=br,mr; tot=0
    if b2 is None:
        dg=max(e[0] for e in g); g={(dg-e[0],e[1],e[2]):c for e,c in g.items()}; b1,b2=F(0),1/b1
    if b1==b2:   # fixed b: drop the variable
        h={}
        for e,c in g.items(): h[(0,e[1],e[2])]=h.get((0,e[1],e[2]),F(0))+c*b1**e[0]
        from math import lcm
        Lc=lcm(*[v.denominator for v in h.values()]); g={e:int(v*Lc) for e,v in h.items() if v}; b1,b2=F(0),F(1)
    B=(b1,b2)
    if br[1] is None: return unbounded(g,b2,m2,delta)
    if m1>0: return tile(g,(B,(m1,m2)),(F(0),F(1)))
    if any(e[1]==0 and e[2]==0 for e in g):
        return tile(g,(B,(F(0),m2)),(F(0),F(1)))
    k=min(e[1]+e[2] for e in g)
    A={(e[0],e[1]+e[2]-k,e[2]):c for e,c in g.items()}      # x=m t : g=m^k A(b,m,t)
    C={(e[0],e[1]+e[2]-k,e[1]):c for e,c in g.items()}      # m=x t : g=x^k C(b,x,t)
    tot+=tile(A,(B,(F(0),delta)),(F(0),F(1)))+tile(C,(B,(F(0),delta)),(F(0),F(1)))
    tot+=tile(g,(B,(F(0),delta)),(delta,F(1)))+tile(g,(B,(delta,m2)),(F(0),F(1)))
    return tot
def cell(i,spec,verbose=True,theta_factor=1):
    br,mr,a,c,rho=spec; Q=quantities(a,c,rho,theta_factor)
    if Q['G'] is None: return False,'gap does not vanish at x=1'
    pt=((br[0]+(br[1] if br[1] is not None else br[0]+2))/2,(mr[0]+mr[1])/2,F(1,3)); done={}; info=[]
    fx={0:br[0]} if br[0]==br[1] else {}
    for kx,f in Q.items():
        if not f.at(*pt)>0: return False,kx+' negative at the sample point'
        for pol in (f.n,f.d):
            for g,e in pol.factor()[1]:
                d={tuple(map(int,t)):int(v) for t,v in g.to_dict().items()}
                if all(v>0 for v in d.values()): continue          # positive for b,m,x>0
                key=str(g)
                if key in done: continue
                val=sum(v*pt[0]**t[0]*pt[1]**t[1]*pt[2]**t[2] for t,v in d.items()); sg=1 if val>0 else -1
                try: done[key]=factor_pos({t:sg*v for t,v in d.items()},br,mr,min(F(1,8),mr[1]/4))
                except Fail as ex: return False,(kx,len(d),ex.args)
                info.append((kx,len(d),done[key]))
    return True,info
if __name__=='__main__':
    ok=True; sel=[int(t) for t in sys.argv[1:]] or list(cells)
    for i in sel:
        t0=time.time(); r,inf=cell(i,cells[i]); ok&=r; print('cell',i,'PROVED' if r else 'NOT PROVED','(quantity, terms, tiles):' if r else '',inf,'%.0fs'%(time.time()-t0),flush=True)
    print('ALL',ok)
