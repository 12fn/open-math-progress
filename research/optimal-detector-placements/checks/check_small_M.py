"""Exact checker for the certificates "Conjecture 5.1 holds for M<=8" (all real 0<=PF<PD<=1, all N>=M).
Python standard library only; integer/rational arithmetic only.  Shares no code with the search.
usage: check_small_M.py certificates/M5.json ...        exit status 0 iff everything is verified.
What is verified is spelled out in proof.md, section 3."""
import sys, json
from fractions import Fraction as Q
from itertools import product
from math import comb
from functools import lru_cache

class Bad(Exception): pass
def need(c,msg):
    if not c: raise Bad(msg)

def partitions(n):
    S={1:{(1,)}}
    for k in range(2,n+1):               # add one unit everywhere
        S[k]={tuple(sorted(p[:i]+(p[i]+1,)+p[i+1:],reverse=True)) for p in S[k-1] for i in range(k-1) if i<len(p)}|{p+(1,) for p in S[k-1]}
    return S[n]
def majorizes(a,b):
    sa=sb=0
    for i in range(sum(a)):
        sa+=a[i] if i<len(a) else 0; sb+=b[i] if i<len(b) else 0
        if sa<sb: return False
    return True

# polynomials in two variables: dict (i,j)->int
def mul(p,q):
    r={}
    for (a,b),c in p.items():
        for (e,g),k in q.items(): r[a+e,b+g]=r.get((a+e,b+g),0)+c*k
    return r
def power(p,n):
    r={(0,0):1}
    for _ in range(n): r=mul(r,p)
    return r
# chart -> (PF, 1-PF, PD, 1-PD) as polynomials in (x,y); root rectangle
CH={"A":(({(1,1):1},{(0,0):1,(1,1):-1},{(0,1):1},{(0,0):1,(0,1):-1}),(Q(0),Q(1),Q(0),Q(5,8))),
    "B":(({(0,0):1,(0,1):-1},{(0,1):1},{(0,0):1,(1,1):-1},{(1,1):1}),(Q(0),Q(1),Q(0),Q(5,8))),
    "C":(({(1,0):1},{(0,0):1,(1,0):-1},{(0,0):1,(0,1):-1},{(0,1):1}),(Q(0),Q(3,8),Q(0),Q(3,8)))}
def extreme_points(ch,r):
    """the points of the rectangle with least and greatest (PF,PD) (both coordinates simultaneously)"""
    x0,x1,y0,y1=r
    return {"A":((x0*y0,y0),(x1*y1,y1)),"B":((1-y1,1-x1*y1),(1-y0,1-x0*y0)),"C":((x0,1-y1),(x1,1-y0))}[ch]
def t_vs(pt,a,b):
    """sign of t-a/b at pt, t=log((1-PF)/(1-PD))/log(PD/PF), with the limits t=PF/(1-PF) on PF=PD, 0 on PF=0, oo on PD=1.
    returns None at (0,1), where t has no limit"""
    f,d=pt
    if f==d: return 1 if f==1 else ((f*b>a*(1-f))-(f*b<a*(1-f)))
    if f==0 and d==1: return None
    u=f**a*(1-f)**b; w=d**a*(1-d)**b
    return (u>w)-(u<w)

@lru_cache(None)
def cell_terms(v,t):
    """N*Pc as sum of  PF^i (1-PF)^j PD^k (1-PD)^l, by brute force over all 2^M readings, using the likelihood
    order at log((1-PF)/(1-PD))/log(PD/PF)=t"""
    M=sum(v); r={}
    site=[j for j,k in enumerate(v) for _ in range(k)]
    for y in product((0,1),repeat=M):
        fire=[0]*len(v); sil=[0]*len(v)
        for q,o in zip(site,y):
            if o: fire[q]+=1
            else: sil[q]+=1
        cand=[(Q(0),0,0)]+[(fire[j]-t*sil[j],fire[j],sil[j]) for j in range(len(v))]  # first: an empty site
        _,k,l=max(cand); A=sum(y); key=(A-k,M-A-l,k,l); r[key]=r.get(key,0)+1
    return r

def check(cert,verbose=True):
    M=cert["M"]; chain=[tuple(c) for c in cert["chain"]]; allp=partitions(M); uni=(1,)*M
    need(set(chain)<=allp and uni not in chain,"chain entries")
    full=chain+[uni]
    for i in range(len(full)):
        for j in range(i+1,len(full)): need(majorizes(full[i],full[j]),"not a chain")
    W=sorted(allp-set(full))
    thr=sorted({Q(a,b) for a in range(1,M) for b in range(1,M) if a+b<=M})
    ncell=len(thr)+1
    def rep(s): return thr[0]/2 if s==0 else thr[-1]*2 if s==ncell-1 else (thr[s-1]+thr[s])/2
    def terms(v,s): return cell_terms(v,rep(s))
    @lru_cache(None)
    def pw(ch,i,n): return power(CH[ch][0][i],n)
    @lru_cache(None)
    def mono(ch,key): return mul(mul(pw(ch,0,key[0]),pw(ch,1,key[1])),mul(pw(ch,2,key[2]),pw(ch,3,key[3])))
    @lru_cache(None)
    def reduced(ch,s,c,w):
        """coefficient matrix of (value(c)-value(w)) / ((1-x) y^k), k<=2 (charts A,B); undivided in chart C"""
        n=M+1; D=[[0]*n for _ in range(n)]
        for v,sg in ((c,1),(w,-1)):
            for key,m in terms(v,s).items():
                for (i,j),z in mono(ch,key).items():
                    if z:
                        need(i<n and j<n,"degree"); D[i][j]+=sg*m*z
        if ch!="C":
            G=[[0]*n for _ in range(n)]
            for j in range(n):              # D=(1-x)G : G_i=G_{i-1}+D_i
                acc=0
                for i in range(n): acc+=D[i][j]; G[i][j]=acc
                need(acc==0,"not divisible by 1-x")
            D=G
            for _ in range(2):
                if all(D[i][0]==0 for i in range(n)): D=[row[1:]+[0] for row in D]
        return D
    def nonneg(ch,s,c,w,r):
        """all tensor Bernstein coefficients on rectangle r are >=0"""
        D=reduced(ch,s,c,w); n=M+1; x0,x1,y0,y1=r
        def onedim(rows,lo,hi):     # rows: list of vectors, polynomial in the row index; result: scaled Bernstein rows
            q=lo.denominator*hi.denominator; a=int(lo*q); h=int((hi-lo)*q); q_=q
            # x=(a+h u)/q ; multiply through by q^M ; u=p/(1+p) ; multiply by (1+p)^M
            sh=[[0]*len(rows[0]) for _ in range(n)]
            for k in range(n):
                for i in range(k+1):
                    z=comb(k,i)*a**(k-i)*h**i*q_**(M-k)
                    if z:
                        for m,e in enumerate(rows[k]): sh[i][m]+=z*e
            out=[[0]*len(rows[0]) for _ in range(n)]
            for i in range(n):
                for j in range(i,n):
                    z=comb(M-i,j-i)
                    for m,e in enumerate(sh[i]): out[j][m]+=z*e
            return out
        B=onedim(D,x0,x1); B=onedim([list(z) for z in zip(*B)],y0,y1)
        return all(e>=0 for row in B for e in row)
    lines={}
    for ch,path,s,w,c in cert["cert"]:
        need(ch in CH and set(path)<={"0","1"} and type(s) is int and 0<=s<ncell,"bad line")
        w=tuple(w); c=tuple(c); need(c in chain and w in W,"bad placements in line")
        lines.setdefault((ch,path),{})[s,w]=c
    prefixes={(ch,p[:k]) for ch,p in lines for k in range(len(p))}
    cnt=[0,0]
    for ch in "ABC":
        def visit(path,r,have):
            cnt[0]+=1
            new=lines.get((ch,path),{})
            for (s,w),c in new.items():
                need(nonneg(ch,s,c,w,r),f"negative Bernstein coefficient: chart {ch} box {path!r} cell {s} {w} vs {c}"); cnt[1]+=1
            have=have|set(new)
            lo,hi=extreme_points(ch,r); smin,smax=0,ncell-1
            for i,q in enumerate(thr):
                if t_vs(lo,q.numerator,q.denominator) in (0,1): smin=max(smin,i+1)      # t>=q on the whole box
                if t_vs(hi,q.numerator,q.denominator) in (0,-1): smax=min(smax,i)       # t<=q on the whole box
            if smin>smax: smin=smax
            if all((s,w) in have for s in range(smin,smax+1) for w in W): return
            need((ch,path) in prefixes,f"uncovered box: chart {ch} {path!r}")
            x0,x1,y0,y1=r
            if len(path)%2==0: m=(x0+x1)/2; k=((x0,m,y0,y1),(m,x1,y0,y1))
            else: m=(y0+y1)/2; k=((x0,x1,y0,m),(x0,x1,m,y1))
            visit(path+"0",k[0],have); visit(path+"1",k[1],have)
        visit("",CH[ch][1],frozenset())
    if verbose: print(f"M={M}: VERIFIED. chain of {len(full)}, {len(W)} other placements, {ncell} order cells, {cnt[0]} boxes, {cnt[1]} polynomial inequalities")
    return True
if __name__=="__main__":
    ok=True
    for fn in sys.argv[1:]:
        try: check(json.load(open(fn)))
        except (Bad,KeyError,ValueError,TypeError) as e: print(fn,"REJECTED:",e); ok=False
    sys.exit(0 if ok and len(sys.argv)>1 else 1)
