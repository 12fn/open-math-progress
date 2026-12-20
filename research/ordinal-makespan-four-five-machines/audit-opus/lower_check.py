# Independent lower-bound check (auditor). Builds every test instance from the proof's
# prose (not from the cert JSON), verifies an explicit offline packing into m unit bins
# with exact rationals, then runs a generic bound-propagation over integer prefix counts
# C_i(t) (monotone, unit steps, sum_i C_i(t)=t) to see whether "every load < R" is contradictory.
from fractions import Fraction as F
import itertools, sys
N=60000
def inst(blocks):  # blocks: list of (count,size) nonincreasing
    return [(c,F(s)) for c,s in blocks if c>0]
def check_pack(blocks,bins,m):
    # bins: list of m lists of per-block counts
    assert len(bins)<=m
    nb=len(blocks)
    for b in bins: assert len(b)==nb
    for j in range(nb): assert sum(b[j] for b in bins)==blocks[j][0],(j,)
    for b in bins: assert sum(b[j]*blocks[j][1] for j in range(nb))<=1
    for j in range(nb-1): assert blocks[j][1]>=blocks[j+1][1]
    assert blocks[-1][1]>=0
def weights(blocks):
    # load_i = sum_t w_t C_i(t) at block ends t
    ends=[];t=0
    for c,s in blocks: t+=c; ends.append(t)
    w={}
    for j,(c,s) in enumerate(blocks):
        nxt=blocks[j+1][1] if j+1<len(blocks) else F(0)
        w[ends[j]]=w.get(ends[j],0)+(s-nxt)
    return w
def prefix_test(m,head,j,k,q,r):
    if head=='U':
        heads=[(j,1)]; slots=(m-j)*q; fill=k-j
    elif head=='F':
        heads=[]; slots=m*q; fill=k
    else:
        assert q%2==0; heads=[(m+1,F(1,2))]; slots=(m-1)*q//2; fill=k-m-1
    assert slots-fill==r,(m,head,k,q,r,slots-fill)
    blocks=heads+[(fill,F(1,q))]
    if r>0: assert N%r==0; blocks.append((N-k,F(r,q*N)))
    blocks=inst(blocks)
    # build bins
    nb=len(blocks); bins=[]
    rem_fill=fill; rem_suf=N-k if r>0 else 0
    if head=='U':
        for _ in range(j): bins.append([1]+[0]*(nb-1))
        per=q; free=r
        for b in range(m-j):
            f=min(per,rem_fill); rem_fill-=f
            row=[0,f]; e=per-f
            if r>0: s=min(e*N//r,rem_suf); rem_suf-=s; row.append(s)
            bins.append(row)
    elif head=='F':
        for b in range(m):
            f=min(q,rem_fill); rem_fill-=f; row=[f]; e=q-f
            if r>0: s=min(e*N//r,rem_suf); rem_suf-=s; row.append(s)
            bins.append(row)
    else:
        bins.append([2,0]+([0] if r>0 else []))
        for b in range(m-1):
            per=q//2; f=min(per,rem_fill); rem_fill-=f; row=[1,f]; e=per-f
            if r>0: s=min(e*N//r,rem_suf); rem_suf-=s; row.append(s)
            bins.append(row)
    check_pack(blocks,bins,m)
    return blocks
def run(m,R,tests,label_fix=True):
    for name,blocks in tests: pass
    pts=sorted({t for _,b in tests for t in weights(b)}|set(range(1,m+2))|{N})
    lo={(i,t):0 for i in range(m) for t in pts}; up={(i,t):t for i in range(m) for t in pts}
    if label_fix:
        for i in range(m):
            for t in pts:
                if t>=i+1: lo[(i,t)]=max(lo[(i,t)],1)
    W=[weights(b) for _,b in tests]
    changed=True; it=0
    while changed:
        it+=1; changed=False
        # monotone + unit-step closure
        for i in range(m):
            for a,b in zip(pts,pts[1:]):
                if lo[(i,b)]<lo[(i,a)]: lo[(i,b)]=lo[(i,a)]; changed=True
                if up[(i,a)]>up[(i,b)]: up[(i,a)]=up[(i,b)]; changed=True
                if up[(i,b)]>up[(i,a)]+(b-a): up[(i,b)]=up[(i,a)]+(b-a); changed=True
                if lo[(i,a)]<lo[(i,b)]-(b-a): lo[(i,a)]=lo[(i,b)]-(b-a); changed=True
        for t in pts:
            for i in range(m):
                v=t-sum(up[(j,t)] for j in range(m) if j!=i)
                if v>lo[(i,t)]: lo[(i,t)]=v; changed=True
                v=t-sum(lo[(j,t)] for j in range(m) if j!=i)
                if v<up[(i,t)]: up[(i,t)]=v; changed=True
        for i in range(m):
            for t in pts:
                if lo[(i,t)]>up[(i,t)]: return ('CONTRADICTION',i,t,it)
        # test constraints: load_i < R
        for w in W:
            for i in range(m):
                base=sum(w[t]*lo[(i,t)] for t in w)
                if base>=R: return ('CONTRADICTION-load',i,it,w)
                for t in w:
                    if w[t]==0: continue
                    # largest c with min-load(c) < R ; min-load monotone in c
                    def ml(c):
                        return sum(w[s]*max(lo[(i,s)], c if s>=t else c-(t-s)) for s in w)
                    a_,b_=lo[(i,t)],up[(i,t)]
                    if ml(a_)>=R: return ('CONTRADICTION-load2',i,t,it)
                    while a_<b_:
                        mid=(a_+b_+1)//2
                        if ml(mid)<R: a_=mid
                        else: b_=mid-1
                    if a_<up[(i,t)]:
                        up[(i,t)]=a_; changed=True
    return ('NO CONTRADICTION',it,lo,up)
def common(m):
    T=[]
    T.append(('m units',inst([(m,1)])))
    T.append(('m-1 units 2 halves',inst([(m-1,1),(2,F(1,2))])))
    for i in range(1,m-1): T.append((f'T{i}',inst([(i,1),(N-i,F(m-i,N))])))
    T.append((f'T{m-1}',inst([(N,F(m,N))])))
    T.append((f'T{m}',inst([(m+1,F(1,2)),(N-m-1,F(m-1,2*N))])))
    # packings of the common tests
    check_pack(T[0][1],[[1 if b==i else 0] for i in range(m) for b in [i]],m)
    check_pack(T[1][1],[[1,0]]*(m-1)+[[0,2]],m)
    for i in range(1,m-1):
        n_=N//(m-i); left=N-i; rows=[[1,0]]*i
        for b in range(m-i): s=min(n_,left); left-=s; rows.append([0,s])
        check_pack(T[1+i][1],rows,m)
    check_pack(T[m][1],[[N//m]]*m,m)
    n_=N//(m-1); left=N-m-1; rows=[[2,0]]
    for b in range(m-1): s=min(n_,left); left-=s; rows.append([1,s])
    check_pack(T[m+1][1],rows,m)
    return T
# ---- m = 4
m=4; R=F(49,34); T=common(4)
rows4=[(11,1,'U',4,2),(11,3,'F',3,1),(11,4,'H',4,0),(35,3,'F',9,1),(35,4,'H',20,0),(69,3,'F',18,3),(69,4,'H',44,2)]
for k,i,h,q,r in rows4: T.append((f'row{k},{i}',prefix_test(4,h,i,k,q,r)))
for k in (35,69):
    b=inst([(2,1),(9,F(1,5)),(k-11,F(1,5*(k-11)))]); check_pack(b,[[1,0,0],[1,0,0],[0,5,0],[0,4,k-11]],4); T.append((f'split{k}',b))
b=inst([(1,1),(34,F(2,34)),(34,F(1,34))]); check_pack(b,[[1,0,0],[0,12,10],[0,11,12],[0,11,12]],4); T.append(('final4',b))
print('m=4 all packings verified;',len(T),'tests')
res=run(4,R,T); print('m=4 full family:',res[0])
# ablations: drop each test and see if contradiction survives (finds which tests are essential)
ess=[]
for j in range(len(T)):
    r_=run(4,R,T[:j]+T[j+1:]);
    if r_[0]=='NO CONTRADICTION': ess.append(T[j][0])
print('m=4 essential tests:',ess)
# sanity: with R slightly larger, the family should NOT be contradictory
print('m=4 at R=49/34+1/10^6:',run(4,R+F(1,10**6),T)[0])
T4=T
# ---- m = 5
m=5; R=F(73,50); T=common(5)
b=inst([(10,F(1,2))]); check_pack(b,[[2]]*5,5); T.append(('ten halves',b))
rows5=[(27,2,'U',9,2),(27,3,'U',12,0),(27,4,'F',6,3),(27,5,'H',12,3),(106,2,'U',35,1),(106,3,'U',52,1),(106,4,'F',22,4),(106,5,'H',50,0)]
for k,i,h,q,r in rows5: T.append((f'row{k},{i}',prefix_test(5,h,i,k,q,r)))
pre=[(1,1),(9,F(6,35)),(17,F(5,35))]
b=inst(pre+[(N-27,F(1,35*N))]); check_pack(b,[[1,0,0,0],[0,5,1,0],[0,4,2,N-27],[0,0,7,0],[0,0,7,0]],5); T.append(('p27+tail',b))
b=inst(pre+[(79,F(1,35*79))]); check_pack(b,[[1,0,0,0],[0,5,1,0],[0,4,2,79],[0,0,7,0],[0,0,7,0]],5); T.append(('p27+79',b))
print('m=5 all packings verified;',len(T),'tests')
res=run(5,R,T); print('m=5 full family:',res[0])
ess=[]
for j in range(len(T)):
    r_=run(5,R,T[:j]+T[j+1:])
    if r_[0]=='NO CONTRADICTION': ess.append(T[j][0])
print('m=5 essential tests:',ess)
print('m=5 at R=73/50+1/10^6:',run(5,R+F(1,10**6),T)[0])
