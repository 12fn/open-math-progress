# Independent check of certificates/strips: exact coefficient identity in 0/1 variables,
# then exact strip maxima by a block transfer-matrix DP (3-pixel cross sections, 4-block memory).
import numpy as np, itertools, sys
L=open('../certificates/strips').read().split('\n'); L=[l for l in L if l.strip()]
pos=0
def row():
    global pos; r=list(map(int,L[pos].split())); pos+=1; return r
nc,=row(); v={}
H=[(a,b) for a in range(0,5) for b in range(-4,5) if 1<=abs(a)+abs(b)<=4 and (a>0 or (a==0 and b>0))]
assert len(H)==20
for _ in range(nc):
    a,b,w=row()
    for h in H:
        if tuple(sorted((abs(h[0]),abs(h[1])),reverse=True))==(a,b):
            assert h not in v; v[h]=w
assert len(v)==20
W=4*sum(v.values()); print("W",W)
N=13; idx=lambda r,c:13*r+c
# target F(x)=sum_h 4v_h (p - A_h) as polynomial in x: lin coeff W at every pixel, pair coeff -4v_h
from collections import defaultdict
tgt=defaultdict(int)
for r in range(N):
    for c in range(N): tgt[(idx(r,c),)]+=W
for h,w in v.items():
    for r in range(N):
        for c in range(N):
            r2,c2=r+h[0],c+h[1]
            if 0<=r2<N and 0<=c2<N:
                i,j=sorted((idx(r,c),idx(r2,c2))); tgt[(i,j)]-=4*w
strips=[]; got=defaultdict(int); const=0
while pos<len(L):
    t,s,cnt=row(); terms=[tuple(row()) for _ in range(cnt)]
    assert t in (0,1) and 0<=s<=10
    pix=set(idx(r,c) for r in range(N) for c in range(N) if ((c if t==0 else r)-s) in (0,1,2))
    for i,j,val in terms:
        assert 169>=i>j>=0
        if i==169:
            assert j in pix; got[(j,)]+=2*val; const-=val
        else:
            assert i in pix and j in pix
            got[(min(i,j),max(i,j))]+=4*val; got[(i,)]-=2*val; got[(j,)]-=2*val; const+=val
    strips.append((t,s,terms,pix))
print("strips",len(strips), "types",sorted((t,s) for t,s,_,_ in strips))
diff={k:tgt[k]-got[k] for k in set(tgt)|set(got) if tgt[k]!=got[k]}
offset=-const
print("identity coefficient mismatches",len(diff)," offset F - sum P_s =",offset)
# strip maxima, in spin variables y in {-1,1}, y_169=1
def smax(t,s,terms):
    blocks=[[ (idx(k,s+m) if t==0 else idx(s+m,k)) for m in range(3)] for k in range(N)]
    where={p:(k,m) for k,b in enumerate(blocks) for m,p in enumerate(b)}
    S=np.array(list(itertools.product([-1,1],repeat=3)),dtype=np.int64)  # 8x3
    per=[[] for _ in range(N)]
    for i,j,val in terms:
        if i==169: per[where[j][0]].append((None,where[j],val))
        else:
            a,b=where[i],where[j]
            if a[0]>b[0]: a,b=b,a
            assert b[0]-a[0]<=4, "span"
            per[b[0]].append((a,b,val))
    M=4  # memory blocks
    cur=np.zeros((1,)*M,dtype=np.int64)  # over blocks k-4..k-1
    for k in range(N):
        dims=[8 if k-M+d>=0 else 1 for d in range(M)]+[8]
        ch=np.zeros(dims,dtype=np.int64)
        def vec(d,m):
            sh=[1]*(M+1); sh[d]=8; return S[:,m].reshape(sh)
        for a,b,w in per[k]:
            yb=vec(M,b[1])
            if a is None: ch=ch+w*yb
            else:
                off=a[0]-(k-M); assert 0<=off<M or off==M
                ch=ch+w*vec(off,a[1])*yb
        tot=cur.reshape(list(cur.shape)+[1])+ch
        assert abs(tot).max()<2**62
        cur=tot.max(axis=0)
    return int(cur.max())
tot=0; ms=[]
for t,s,terms,_ in strips:
    m=smax(t,s,terms); ms.append(m); tot+=m
print("maxima",ms); print("sum",tot," upper F <=",offset+tot," 59W=",59*W," ok",offset+tot<59*W, " bound/W=",(offset+tot)/W)
# witness check of the identity
g=[l.strip() for l in open('../certificates/13.grid') if l.strip()]
x=[int(g[r][c]) for r in range(N) for c in range(N)]
Fx=sum(tgt[k]*(x[k[0]] if len(k)==1 else x[k[0]]*x[k[1]]) for k in tgt)
y=[2*b-1 for b in x]+[1]
Px=sum(val*y[i]*y[j] for _,_,terms,_ in strips for i,j,val in terms)
print("witness F",Fx," offset+sumP",offset+Px)
