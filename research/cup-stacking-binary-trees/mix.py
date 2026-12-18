# Exploration of the two-class "mix" recursion on complete states (K=3).
# state for weight h: (lev, vec) : every T_lev can be brought to a population with vec[j] objects of type (h-j, j).
import json, glob, sys
from fractions import Fraction as Fr
K=3
def final_pop(c):
    """population X at the top merge level of a shave schedule (same arithmetic as checker.check_shave)"""
    h,K_,L0,L1=c['h'],c['K'],c['L0'],c['L1']
    cur={}
    for pop,cnt in [(b[0],b[1]) for b in c['base']]:
        for t in pop: cur[tuple(t)]=cur.get(tuple(t),0)+cnt
    steps={}
    for L,t,i,k,u in c['steps']: steps.setdefault(L,[]).append((tuple(t),i,k,u))
    top=max(steps) if steps else L0
    for L in range(L0+1,top+1):
        unit=2**max(0,L-1-L1); used={}; cre={}
        for (b,j),i,k,u in steps.get(L,[]):
            a=2*L-j-i; n=u*unit
            used[(b,j)]=used.get((b,j),0)+n; used[(a,i)]=used.get((a,i),0)+k*n; cre[(b+k*a,j)]=cre.get((b+k*a,j),0)+n
        cur={t:2*(cur.get(t,0)-used.get(t,0)+cre.get(t,0)) for t in set(cur)|set(cre)}
        cur={t:v for t,v in cur.items() if v}
    vec=[0]*4
    for (a,j),v in cur.items():
        assert a+j==h and v>0; vec[j]=v
    return top,tuple(vec)
def base_states():
    S={}
    for f in glob.glob('sched/K3_h*.json'):
        c=json.load(open(f)); top,vec=final_pop(c)
        assert sum(vec[j]*(c['h']-j) for j in range(4))==15*2**(top-3)
        S.setdefault(c['h'],[]).append((top,vec,('ilp',)))
    return S
def solve4(Mx,rhs):
    n=len(rhs); A=[[Fr(x) for x in r]+[Fr(b)] for r,b in zip(Mx,rhs)]
    for col in range(n):
        p=None
        for r in range(col,n):
            if A[r][col]!=0: p=r;break
        if p is None: return None
        A[col],A[p]=A[p],A[col]
        pv=A[col][col]; A[col]=[x/pv for x in A[col]]
        for r in range(n):
            if r!=col and A[r][col]!=0:
                f=A[r][col]; A[r]=[x-f*y for x,y in zip(A[r],A[col])]
    return [A[r][n] for r in range(n)]
def roles(h,v,Y,Z):
    """classes v (vector Y) and v+1 (vector Z), counts per common subtree. returns (a,b) receiver vectors or None."""
    c=2*v-h
    E=[j for j in range(4) if (j-v)%2==0]; O=[j for j in range(4) if (j-v)%2]
    # unknowns: a_j (j=0..3), b_j (j=0..3)  -> index 0..7
    rows=[];rhs=[]
    def val(k): return 0<=k<=3
    fixed_a=[j for j in range(4) if j not in (c,c+1)]
    fixed_b=[j for j in range(4) if j not in (c+1,c+2)]
    for j in fixed_a: r=[0]*8; r[j]=1; rows.append(r); rhs.append(Y[j])
    for j in fixed_b: r=[0]*8; r[4+j]=1; rows.append(r); rhs.append(Z[j])
    # merge-type equations
    def eq(mover_cls,kind,recv_cls,kinds):
        r=[0]*8
        for j in kinds: r[(0 if recv_cls==1 else 4)+j]+=1
        if val(kind):
            r[(0 if mover_cls==1 else 4)+kind]+=1
            rows.append(r); rhs.append(Y[kind] if mover_cls==1 else Z[kind])
        else:
            rows.append(r); rhs.append(0)
    eq(1,c,1,E); eq(1,c+1,2,E); eq(2,c+1,1,O); eq(2,c+2,2,O)
    if len(rows)!=8:
        return 'shape',len(rows)
    sol=solve4(rows,rhs)
    if sol is None: return None
    if any(x<0 or x.denominator!=1 for x in sol): return None
    a=[int(x) for x in sol[:4]]; b=[int(x) for x in sol[4:]]
    if any(a[j]>Y[j] for j in range(4)) or any(b[j]>Z[j] for j in range(4)): return None
    return a,b
def step(h,S,Nmax=6,vs=None,verbose=False):
    out=[]
    vlist=vs if vs else [-(-h//2)]
    for v in vlist:
        c=2*v-h
        if not(-2<=c<=3): continue
        for s1 in S.get(v,[]):
            for s2 in S.get(v+1,[]):
                l=max(s1[0],s2[0])
                y=[x*2**(l-s1[0]) for x in s1[1]]; z=[x*2**(l-s2[0]) for x in s2[1]]
                for N in range(1,Nmax+1):
                    L0=l+N
                    for t1 in range(0,2**N+1):
                        t2=2**N-t1
                        Y=[t1*x for x in y]; Z=[t2*x for x in z]
                        r=roles(h,v,Y,Z)
                        if r is None or r[0]=='shape': continue
                        a,b=r
                        # merge levels
                        levs=[]
                        for j in range(4):
                            if a[j]+b[j]:
                                ws=v if (j-v)%2==0 else v+1
                                levs.append((ws+j)//2)
                        if min(levs)<L0+1: continue
                        top=max(levs)
                        if top>h: continue
                        vec=tuple((a[j]+b[j])*2**(top-L0) for j in range(4))
                        assert sum(vec[j]*(h-j) for j in range(4))==15*2**(top-3),(h,v,vec,top)
                        out.append((top,vec,('mix',v,s1[:2],s2[:2],N,t1)))
    return out
if __name__=="__main__":
    S=base_states()
    H0,H1=int(sys.argv[1]),int(sys.argv[2])
    keep=int(sys.argv[3]) if len(sys.argv)>3 else 4
    miss=[]
    for h in range(H0,H1+1):
        r=step(h,S,vs=[-(-h//2)-1,-(-h//2),-(-h//2)+1])
        if not r:
            if h not in S: miss.append(h)
            print(h,'no mix; have' ,len(S.get(h,[])),flush=True); continue
        # keep diverse: lowest top, most balanced
        r.sort(key=lambda s:(s[0],-min(s[1])/sum(s[1])))
        S.setdefault(h,[]).extend(r[:keep])
        f=[round(x/sum(r[0][1]),3) for x in r[0][1]]
        print(h,'mix options',len(r),'best top',r[0][0],'dist',f,r[0][2][1],r[0][2][4:],flush=True)
    print('missing',miss)
