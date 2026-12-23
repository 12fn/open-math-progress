"""Exact checker for the finite parts of "Conjecture 5.1 fails for every M>=9 and every N>=M".
Python standard library only, exact rational arithmetic.   usage: check_all_M.py certificates/failures.json
Part 1 (M=9..14): two parameter points with incomparable unique optima, straight from the definition of P_e.
Part 2 (13<=M<=59): Lemma B of proof.md (some part is >=3) for PF=1/M in the limit PD->PF.
Part 3 (13<=M<=399): at PD=1, PF=1/c every optimal placement has parts <=2 and fewer parts than Lemma A forces in Part 2."""
import sys, json
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt

class Bad(Exception): pass
def need(c,m):
    if not c: raise Bad(m)
def partitions(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in partitions(n-k,k): yield (k,)+r
def incomparable(a,b):
    n=sum(a); s=[[sum(v[:i]) for i in range(1,n+1)] for v in (a,b)]
    return any(x>y for x,y in zip(*s)) and any(x<y for x,y in zip(*s))
def correct(v,f,d,empty):
    """N*(1-P_e): sum over readings of max_k p_k(y); readings grouped by the number of alarms at each site"""
    M=sum(v); tot=Q(0); Pf=[f**i for i in range(M+1)]; Qf=[(1-f)**i for i in range(M+1)]; Pd=[d**i for i in range(M+1)]; Qd=[(1-d)**i for i in range(M+1)]
    # equal sites are interchangeable: enumerate multisets of alarm counts
    def groups(i):
        if i==len(v): yield (),1; return
        j=i
        while j<len(v) and v[j]==v[i]: j+=1
        def ms(cnt,top):
            if cnt==0: yield (); return
            for a in range(top,-1,-1):
                for r in ms(cnt-1,a): yield (a,)+r
        for t in ms(j-i,v[i]):
            w=1; left=j-i
            for a in set(t): k=t.count(a); w*=comb(left,k)*comb(v[i],a)**k; left-=k
            for r,w2 in groups(j): yield t+r,w*w2
    for al,w in groups(0):
        A=sum(al)
        c=[Pd[a]*Qd[k-a]*Pf[A-a]*Qf[M-k-A+a] for k,a in set(zip(v,al))]
        if empty: c.append(Pf[A]*Qf[M-A])
        tot+=w*max(c)
    return tot
def part1(points):
    need(sorted(p["M"] for p in points)==list(range(9,15)),"wrong list of M")
    for p in points:
        M=p["M"]; P=list(partitions(M,M)); win=[]
        for q in p["points"]:
            f,d,v=Q(q["PF"]),Q(q["PD"]),tuple(q["best"]); need(0<f<d<1 and v in P,"bad point")
            for empty_everywhere in (True,False):      # N>M, then N=M
                a=correct(v,f,d,empty_everywhere or len(v)<M)
                lead=min(a-correct(w,f,d,empty_everywhere or len(w)<M) for w in P if w!=v)
                need(lead>0,f"M={M}: {v} is not the unique optimum at {f},{d}")
            win.append(v)
        need(len(win)==2 and incomparable(*win),f"M={M}: comparable")
        print(f"part 1, M={M}: {win[0]} at ({p['points'][0]['PF']},{p['points'][0]['PD']}) and {win[1]} at ({p['points'][1]['PF']},{p['points'][1]['PD']}): unique optima for all N>=M, incomparable")
def Phi(v,f):
    """E max(0, max_j (Bin(v_j,f)-v_j f)), exact"""
    kinds=sorted(set(v)); val=sorted({Q(0)}|{a-k*f for k in kinds for a in range(k+1) if a-k*f>0})
    tot=Q(0); prev=Q(0)
    for t in val:
        F=Q(1)
        for k in kinds: F*=sum((comb(k,a)*f**a*(1-f)**(k-a) for a in range(k+1) if a-k*f<=t),Q(0))**v.count(k)
        tot+=t*(F-prev); prev=F
    need(prev==1,"cdf"); return tot
def ones_forced(M):
    """least integer m1 allowed by Lemma A: (1-1/M)^(M-2) (1+(M-m1-2)/(M-1)) <= 1/2"""
    c=(1-Q(1,M))**(M-2)
    return next(m for m in range(M) if c*(1+Q(M-m-2,M-1))<=Q(1,2))
def part2(lo=13,hi=59):
    for M in range(lo,hi+1):
        f=Q(1,M); m1=ones_forced(M); need(m1>=3,"m1")
        ks=[k for k in range(M//2+1) if M-2*k>=m1]
        rival=max(Phi((3,)+(2,)*k+(1,)*(M-3-2*k),f) for k in ks if M-3-2*k>=0)
        for k in ks: need(Phi((2,)*k+(1,)*(M-2*k),f)<rival,f"M={M}, k={k}")
    print(f"part 2, M={lo}..{hi}: every (2^k,1^m) with enough ones is beaten by a placement with a part 3")
def cof(M):
    """c with PF=1/c in part 3: the least integer with c>=1.3*sqrt(M), at least 4"""
    r=isqrt(169*M//100)
    while 100*r*r<169*M: r+=1
    return max(4,r)
def part3(lo=13,hi=399,c_of=cof):
    done={}
    for M in range(lo,hi+1): done.setdefault(c_of(M),[]).append(M)
    for c,Ms in sorted(done.items()):
        top=max(Ms)
        # integer DP: G[n]/c^n = best value of 1+(1-f^v1)(1+(1-f^v2)(...)) over partitions of n with parts <=m
        G=[c**n for n in range(top+1)]   # parts <=0: placeholder, only n=0 valid
        valid=[n==0 for n in range(top+1)]
        G2=None; bad=[None]*(top+1)      # bad[n]: best with largest part >=3
        for m in range(1,top+1):
            new=G[:]
            for n in range(m,top+1):
                # largest part m followed by a partition of n-m into parts <=m ; new[] already allows m
                x=c**n+(c**m-1)*new[n-m]
                if m>=3 and (bad[n] is None or x>bad[n]): bad[n]=x
                if not valid[n] or x>new[n]: new[n]=x; valid[n]=True
            G=new
            if m==2: G2=G[:]
        for M in Ms:
            need(bad[M]<G2[M],f"M={M}, c={c}: a part >=3 is optimal at PD=1")
            f=Q(1,c); n_forced=ones_forced(M)+1
            for k in range(0,M//2+1):    # all optimal (2^k,1^m) have few parts
                m=M-2*k; n=k+m
                if n<n_forced: break
                a=1-f*f; b=1-f
                x=sum((a**i for i in range(k+1)),Q(0))+a**k*sum((b**i for i in range(1,m+1)),Q(0))
                need(x*c**M<G2[M],f"M={M}, c={c}: optimum with {n} parts")
    print(f"part 3, M={lo}..{hi}: at PD=1 all optima have parts <=2 and fewer parts than at PF=1/M, PD->PF")
if __name__=="__main__":
    try:
        cert=json.load(open(sys.argv[1])); part1(cert["points"]); part2(); part3()
        print("VERIFIED")
    except (Bad,KeyError,ValueError,TypeError) as e: print("REJECTED:",e); sys.exit(1)
