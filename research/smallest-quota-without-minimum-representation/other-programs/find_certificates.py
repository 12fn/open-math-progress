# Method 1, the search (needs numpy and scipy; not needed for check.sh). Writes the certificate file for one quota.
#   python3 find_certificates.py q OUTFILE.json
# box: lo[v] <= number of players of weight v <= hi[v] (hi may be infinite), v = 1..q-1
# L[v] = proved lower bound for x_v in every integer representation of every game in the box.
# If v -> L[v] represents every game of the box, L is the minimum representation there. Otherwise the box is cut in two.
# Floating-point linear programming only proposes the multipliers; they are kept only if they pass a test with fractions.
import sys,time,math,json
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
q=int(sys.argv[1]); outfile=sys.argv[2]
INF=10**6; V=list(range(1,q)); cap={v:-(-q//v) for v in V}
stat=dict(lp=0,lpfail=0,box=0,ok=0,nogame=0,split=0)
cache={}; CERT={}   # certificates: key -> (bound, [(num,den,coalition)],[...])
def coal(types):          # types: list of (weight,count): all minimal winning / maximal losing count vectors
    W=[];T=[]
    n=len(types)
    ws=[w for w,_ in types]; cs=[c for _,c in types]
    def rec(i,s,cur):
        if i==n:
            if s>=q:
                if all(k==0 or s-w<q for k,w in zip(cur,ws)): W.append(tuple(cur))
            else:
                if all(k==c or s+w>=q for k,w,c in zip(cur,ws,cs)): T.append(tuple(cur))
            return
        for k in range(cs[i]+1):
            t=s+k*ws[i]
            if t>=q+ws[i]: break        # cannot be minimal winning
            rec(i+1,t,cur+[k])
    rec(0,0,[])
    return W,T
def bound(M,v):           # M dict of counts with M[v]>=1 ; returns proven integer bound for ONE player of weight v
    key=(tuple(sorted(M.items())),v)
    if key in cache: return cache[key]
    types=[(v,1)]+[(u,c-(u==v)) for u,c in sorted(M.items()) if c-(u==v)>0]
    W,T=coal(types)
    r=0
    if W and T:
        stat['lp']+=1
        n=len(types); a=len(W); b=len(T)
        A=np.zeros((n,a+b)); 
        A[:,:a]=np.array(W).T; A[:,a:]=-np.array(T).T
        rhs=np.zeros(n); rhs[0]=1
        c=np.zeros(a+b); c[a:]=-1
        Aeq=np.zeros((1,a+b)); Aeq[0,:a]=1; Aeq[0,a:]=-1
        s=linprog(c,A_ub=A,b_ub=rhs,A_eq=Aeq,b_eq=[0],method='highs-ds')
        if s.status!=0: stat['lpfail']+=1
        else:
            sup=[(j,F(float(s.x[j])).limit_denominator(2000)) for j in range(a+b) if s.x[j]>1e-9]
            kz=sum((f for j,f in sup if j>=a),F(0)); ky=sum((f for j,f in sup if j<a),F(0))
            ok= ky>=kz and all(f>0 for _,f in sup)
            for i in range(n):
                t=sum((f*(W[j][i] if j<a else -T[j-a][i]) for j,f in sup),F(0))
                if t>(1 if i==0 else 0): ok=False
            if ok:
                r=math.ceil(kz); D=1
                for _,f in sup: D=D*f.denominator//math.gcd(D,f.denominator)
                CERT[key]=(r,D,[u for u,_ in types],[(int(f*D),W[j]) for j,f in sup if j<a],[(int(f*D),T[j-a]) for j,f in sup if j>=a])
            else: stat['lpfail']+=1
    cache[key]=r
    return r
def knap(L,hi):           # returns (maxlose,Mlose,minwin,Mwin) for x->L over all multisets <= hi
    lose=[None]*q; lose[0]=(0,())
    win=[None]*(q+1); win[0]=(0,())
    for v in V:
        if hi[v]==0: continue
        nl=list(lose); nw=list(win)
        for k in range(1,min(hi[v],cap[v])+1):
            for s in range(q+1):
                t=s+k*v
                if t<q and lose[s]is not None:
                    c=lose[s][0]+k*L[v]
                    if nl[t] is None or c>nl[t][0]: nl[t]=(c,lose[s][1]+((v,k),))
                t2=min(q,t)
                if win[s] is not None:
                    c=win[s][0]+k*L[v]
                    if nw[t2] is None or c<nw[t2][0]: nw[t2]=(c,win[s][1]+((v,k),))
        lose=nl;win=nw
    ml=max((x for x in lose if x),key=lambda x:x[0])
    return ml[0],dict(ml[1]),(win[q][0] if win[q] else None),(dict(win[q][1]) if win[q] else None)
exc=[]
t0=time.time()
root=({v:0 for v in V},{v:INF for v in V},{v:0 for v in V},{})
TREE=[]
stack=[root]
while stack:
    lo,hi,L0,C0=stack.pop(); stat['box']+=1
    if sum(v*min(hi[v],cap[v]) for v in V)<q: stat['nogame']+=1; TREE.append(['n']); continue
    C=dict(C0); L=dict(L0); act=[v for v in V if hi[v]>0]
    M0={v:min(lo[v],cap[v]) for v in V if lo[v]>0}
    tried=set(); done=False
    while True:
        ml,Ml,mw,Mw=knap(L,hi)
        if mw is None or mw>ml: done=True;break
        # only improve bounds for weights that matter in the violation
        todo=[v for v in set(Ml)|set(Mw) if v not in tried and L[v]<v]
        if not todo: break
        for v in todo:
            tried.add(v); M=dict(M0); M[v]=max(M.get(v,0),1)
            z=bound(M,v)
            if z>L[v]: L[v]=z; C[v]=(tuple(sorted(M.items())),v)
    if done: stat['ok']+=1; TREE.append(['ok',[(v,L[v],C.get(v)) for v in act]]); continue
    cand=[v for v in V if lo[v]<min(hi[v],cap[v]) and max(Ml.get(v,0),Mw.get(v,0))>lo[v]]
    if not cand: cand=[v for v in V if lo[v]<min(hi[v],cap[v])]
    if not cand: exc.append((lo,hi,dict(L))); TREE.append(['x']); continue
    v=min(cand)
    stat['split']+=1; TREE.append(['s',v])
    hA=dict(hi);hA[v]=lo[v]; lB=dict(lo); lB[v]+=1
    stack.append((lo,hA,L,C)); stack.append((lB,hi,L,C))
ids={};cl=[];out=[]
for n in TREE:
    if n[0]!='ok': out.append(n); continue
    r=[]
    for v,l,k in n[1]:
        if k is None: r.append([v,0,-1]); continue
        if k not in ids: ids[k]=len(cl); cl.append([k[0],k[1]]+list(CERT[k]))
        r.append([v,l,ids[k]])
    out.append(['ok',r])
with open(outfile,'w') as f: json.dump(dict(q=q,certs=cl,tree=out),f,separators=(',',':'))
print('q',q,stat,'boxes left open',len(exc),'time %.1f'%(time.time()-t0))
for lo,hi,l in exc: print('  ',{v:(lo[v],'inf' if hi[v]==INF else hi[v]) for v in V if hi[v]>0},'bounds',{v:l[v] for v in V if hi[v]>0})
