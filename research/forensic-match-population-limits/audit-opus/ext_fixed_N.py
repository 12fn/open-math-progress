"""EXTENSION certificate at fixed N: P_M/P_U < 2^{p(L-1)} for EVERY 0<u<1.
g_X(q)=P_X/q^{mL} is the match probability given no mutation in the sample; it is nondecreasing in q (couple the mutations:
fewer mutations can only add matches). So on [a,b]: P_M/P_U = g_M/g_U <= g_M(b)/g_U(a). A chain 0=q_0<...<q_r=1 with
g_M(q_{i+1}) < B g_U(q_i) in exact rationals proves the bound. Floats only choose the chain."""
import sys,time
from engine import *
class Sys:
    def __init__(s,ev,mode,N):
        s.ev=ev; s.T=system(ev,mode,2*N,Fr(1)); s.ks=list(s.T); s.e=ecount(next(iter(ev)))
        assert all(ecount(k)==s.e for k in ev)
        assert all(sum(d.values())==1 for d in s.T.values())
        s.TF={k:{a:float(w) for a,w in d.items()} for k,d in s.T.items()}
        # solve order: strongly connected classes via ecount and reachability
        s.reach={}
        for k in s.ks:
            seen={k}; st=[k]
            while st:
                for a in s.T[st.pop()]:
                    if any(a) and a not in seen: seen.add(a); st.append(a)
            s.reach[k]=seen
        left=set(s.ks); s.scc=[]
        while left:
            k=min(left,key=lambda k:len(s.reach[k])); c=[j for j in s.reach[k] if k in s.reach[j]]
            s.scc.append(c); left-=set(c)
    def g(s,q,exact):
        T=s.T if exact else s.TF; one=Fr(1) if exact else 1.0; q=Fr(q) if exact else float(q)
        if q==0: return sum(c*T[k].get(next(a for a in [*T[k],None] if a is None or not any(a)),0*one) for k,c in s.ev.items())
        x={}
        for c in s.scc:
            n=len(c); ix={k:i for i,k in enumerate(c)}
            A=[[one*(i==j) for j in range(n)]+[0*one] for i in range(n)]
            for k in c:
                f=q**ecount(k)
                for a,w in T[k].items():
                    if a in ix: A[ix[k]][ix[a]]-=f*w
                    else: A[ix[k]][n]+=f*w*(x[a] if any(a) else one)
            for i in range(n):
                p=max(range(i,n),key=lambda r:abs(A[r][i])); A[i],A[p]=A[p],A[i]
                iv=one/A[i][i]; A[i]=[v*iv for v in A[i]]
                for r in range(n):
                    if r!=i and A[r][i]!=0:
                        m=A[r][i]; A[r]=[v-m*w for v,w in zip(A[r],A[i])]
            for k in c: x[k]=A[ix[k]][n]
        return sum(c*x[k] for k,c in s.ev.items())/q**s.e
def certify(f,p,L,N,limit=240):
    t=time.time(); B=2**(p*(L-1)); U,M=Sys(f(L),'U',N),Sys(f(L),'M',N)
    a=Fr(0); gu=U.g(a,True); n=0; worst=0
    while a<1:
        if time.time()-t>limit: print(f.__name__,'L',L,'N',N,'TIMEOUT at q',float(a),n); return False
        fu=float(gu); lo,hi=float(a),1.0
        if M.g(1,False)<B*fu*(1-1e-9): b=Fr(1)
        else:
            for _ in range(30):
                mid=(lo+hi)/2
                if M.g(mid,False)<B*fu*(1-1e-7): lo=mid
                else: hi=mid
            k=4
            while Fr(int(lo*10**k),10**k)-a<Fr(9,10)*(Fr(lo)-a): k+=1
            b=Fr(int(lo*10**k),10**k)
        assert b>a
        gm=M.g(b,True); assert gm<B*gu; worst=max(worst,float(gm/(B*gu)))
        a=b; n+=1
        if a<1: gu=U.g(a,True)
    print(f.__name__,'L',L,'N',N,'bound',B,'CERTIFIED for all 0<u<1; steps',n,'sec',round(time.time()-t,1),flush=True); return True
if __name__=='__main__':
    for N in (1,2,3,4,5,10,100,10**4,10**5): certify(hap,1,3,N)
    for N in (2,3,4,5,10,100): certify(geno,2,2,N)
    certify(geno,2,2,10**4,1500)
