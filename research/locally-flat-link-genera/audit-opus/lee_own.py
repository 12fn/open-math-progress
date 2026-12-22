"""Own Lee-homology filtration test over F_p (p odd prime => valid Lee theory). Dense linear algebra, no use of their certificates.
Bound tested: g_s>=G if some cycle in F^{>=T}, T=2G+r, has class with nonzero coefficient on [o] and (free) others,
or if s_o in F^{>=T-2}+im d."""
import numpy as np,sys
from t3 import *
p0=32003
def lee(p,mirror):
    n=p.n;r=len(p.comp);lab=p.comp and p.lab
    # crossing (a,b,c,d): 0-smoothing pairs (a,b),(c,d); 1-smoothing (b,c),(d,a)  [KnotTheory X convention]
    sg=[-x for x in p.sg] if mirror else p.sg
    pr0=[((a,b),(c,d)) for a,b,c,d in p.c];pr1=[((b,c),(d,a)) for a,b,c,d in p.c]
    if mirror:pr0,pr1=pr1,pr0
    nm=sum(x<0 for x in sg);w=sum(sg);m=2*n
    def circ(mask):
        par=list(range(m+1))
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        for i in range(n):
            for a,b in (pr1 if mask>>i&1 else pr0)[i]:par[f(a)]=f(b)
        ro={};lb=[0]*(m+1)
        for x in range(1,m+1):lb[x]=ro.setdefault(f(x),len(ro))
        return lb,len(ro)
    cc={}
    masks=lambda k:[sum(1<<i for i in I) for I in itertools.combinations(range(n),k)]
    M0=masks(nm);M1=masks(nm-1) if nm else []
    for x in M0+M1:cc[x]=circ(x)
    # generators label bits: bit=1 ->'1'(v+), 0->X ; q = w-? : q=j1 - jX + (hom deg) + ... = 2j-m' + |mask| + n+ -2n-  ; |mask|=n- => 2j-m'+w
    q=lambda mask,l:2*bin(l).count('1')-cc[mask][1]+bin(mask).count('1')+ (n-nm)-2*nm
    ix0={};q0=[]
    for x in M0:
        for l in range(1<<cc[x][1]):ix0[x,l]=len(q0);q0.append(q(x,l))
    q0=np.array(q0)
    cols=[]
    for x in M1:
        lb,k=cc[x]
        for l in range(1<<k):
            v={}
            for i in range(n):
                if x>>i&1:continue
                y=x|1<<i;lb2,k2=cc[y];s=-1 if bin(x&((1<<i)-1)).count('1')&1 else 1
                (a,b),(c,d)=pr0[i]
                ca,cb=lb[a],lb[c]
                base=0;inv=set()
                # transfer untouched circles
                for e in range(1,m+1):
                    if lb[e] not in(ca,cb) and l>>lb[e]&1:base|=1<<lb2[e]
                if ca!=cb: # merge
                    t=lb2[a];u,vv=l>>ca&1,l>>cb&1
                    # 1*1=1,1*X=X,X*X=1 (Lee X^2=1)
                    res=1 if u==vv else 0
                    key=ix0[y,base|(res<<t)];v[key]=v.get(key,0)+s
                else:
                    (a2,b2),(c2,d2)=pr1[i];t1,t2=lb2[a2],lb2[c2];assert t1!=t2
                    outs=[(1,0),(0,1)] if l>>ca&1 else [(0,0),(1,1)]  # D1=1X+X1 ; DX=XX+11
                    for u,vv in outs:
                        key=ix0[y,base|(u<<t1)|(vv<<t2)];v[key]=v.get(key,0)+s
            cols.append(v)
    # canonical classes for orientations o' with homological degree 0
    can=[]
    comps=len(p.comp)
    for fl in range(1<<comps):
        ss=[x*(-1 if (fl>>p.lab[a]&1)!=(fl>>p.lab[b]&1) else 1) for x,(a,b,c,d) in zip(sg,p.c)]
        mask=sum(1<<i for i in range(n) if ss[i]<0)
        if bin(mask).count('1')!=nm:continue
        lb,k=cc[mask]
        # signs a/b on circles: need opposite labels at every crossing joining: 2-colour the Seifert graph such that circles
        # adjacent at a crossing get opposite signs (Lee/Rasmussen property => cycle). graph is bipartite.
        colr={};adj=[[] for _ in range(k)]
        for i in range(n):
            (a,b),(c,d)=(pr1 if mask>>i&1 else pr0)[i]
            assert lb[a]!=lb[c];adj[lb[a]].append(lb[c]);adj[lb[c]].append(lb[a])
        st=[(0,1)]
        while st:
            f,c_=st.pop()
            if f in colr:assert colr[f]==c_;continue
            colr[f]=c_;st+=[(g,-c_) for g in adj[f]]
        assert len(colr)==k
        if fl>>0&1: colr={f:-c_ for f,c_ in colr.items()}  # fl and complement give the two global signs (consistent choice)
        v={}
        for l in range(1<<k):
            co=1
            for f in range(k):
                if not l>>f&1:pass
                else:co*=colr[f]
            v[ix0[mask,l]]=co
        can.append((fl,v))
    return q0,cols,can,w,len(M0)
def solve_in(rows_sel,cols,targets_free,rhs):
    """is rhs|sel in span(cols+free)|sel mod p0 ?"""
    mp={g:i for i,g in enumerate(rows_sel)};allc=cols+targets_free+[rhs]
    A=np.zeros((len(rows_sel),len(allc)),dtype=np.int64)
    for j,v in enumerate(allc):
        for g,x in v.items():
            if g in mp:A[mp[g],j]=x%p0
    A=A[:, [j for j in range(len(allc)) if j==len(allc)-1 or A[:,j].any()]]
    r=0;nc=A.shape[1]
    for j in range(nc-1):
        z=np.nonzero(A[r:,j])[0]
        if len(z)==0:continue
        z=z[0]+r
        if z!=r:A[[r,z]]=A[[z,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p0)%p0
        o=np.nonzero(A[r+1:,j])[0]+r+1
        if len(o):A[o,j:]=(A[o,j:]-np.outer(A[o,j],A[r,j:]))%p0
        r+=1
        if r==A.shape[0]:return True
    return not A[r:,-1].any()
def bound(name):
    p=PD(R[name]);r=len(p.comp);best={}
    for mir in(0,1):
        q0,cols,can,w,_=lee(p,mir)
        full=(1<<r)-1
        so=dict(next(v for f,v in can if f==0));oth=[v for f,v in can if f!=0]
        # sanity: canonical chains are independent of boundaries globally tested elsewhere
        G=0;how=None
        for g in range(1,6):
            T=2*g+r
            s1=[i for i in range(len(q0)) if q0[i]<T-2];s2=[i for i in range(len(q0)) if q0[i]<T]
            a=solve_in(s1,cols,[],so);b=a or solve_in(s2,cols,oth,so)
            if b:G=g;how='class' if a else 'mod-others'
            else:break
        best[mir]=(G,how)
    return best
if __name__=='__main__':
    L=sys.argv[1:] or [n for n in CS if CS[n]['separation']]
    ok=0
    for n in L:
        b=bound(n);G=max(x[0] for x in b.values());t=CS[n]['smooth']
        ok+=str(G)==t
        print(n,b,'claimed',t,'LinkInfo',R[n]['smooth_four_genus'],'OK' if str(G)==t else 'MISMATCH',flush=True)
    print('agree',ok,'of',len(L))
