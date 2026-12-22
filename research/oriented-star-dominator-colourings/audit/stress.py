from collections import defaultdict
from random import Random
rng=Random(27523)
def formula(m,k):
    q,r=divmod(k,4)
    h=m*q+[0,1,1,m][r];L=m*(k//2)+k%2
    delta=2*L-3*h-(max(0,m-2) if r!=3 else 0)
    assert delta==([q,q-1,q-1,q+1] if m==1 else
                    [m*(q-1)+2,m*(q-1)+1,m*(q+1)-1,m*(q-1)+2])[r]
    if delta<=0:assert k in (1,3) or (m==1 and k in (2,5,6))
    assert (k-1+3)//4*m+(r==1 and k>1)>=h or k==1
    assert max(0,(k-2+3)//4)*m+1>=h
    n=m*k+1
    lo=h+2-int(k==1 or (m==1 and k in (2,5)))
    hi=n-max(0,m-2)
    assert 2<=lo<=hi<=n
    if m>=2:assert hi==m*(k-1)+3
    if m==2:assert lo==(2 if k==1 else (k+1)//2+2)
    if m in (1,2) and n>=4:
        p=n//4+2+int(n%4>=2)-int(n==6)
        assert p==lo and hi==n
    return h,L,lo,hi
def graph(m,k):
    return [(j-1 if (j-1)%k else 0,j) for j in range(1,m*k+1)]
def subsets(m,k):
    h,L,_,_=formula(m,k);ed=graph(m,k);n=m*k+1;N=1<<n
    cover=[0]*N;vertex=[0]*N
    for i,(a,b) in enumerate(ed):
        vertex[1<<a]|=1<<i;vertex[1<<b]|=1<<i
    for a,b in ed:
        cover[1<<b]|=vertex[1<<a];cover[1<<a]|=vertex[1<<b]
    for j in range(1,n):
        d=(j-1)%k+1
        assert cover[1<<j]==sum(1<<i for i in range(n-1) if
            (i//k==(j-1)//k and d-1<=i%k+1<=d+2) or (d==1 and i%k==0))
    assert cover[1]==sum(1<<i for i in range(n-1) if i%k<2)
    minR=minV=n;unique=[];all_edges=(1<<(n-1))-1
    for s in range(1,N):
        bit=s&-s
        cover[s]=cover[s-bit]|cover[bit];vertex[s]=vertex[s-bit]|vertex[bit]
        num=s.bit_count()
        if vertex[s]==all_edges:
            minV=min(minV,num)
            if (m,k)==(1,6) and num==3:unique.append(s)
        if cover[s]==all_edges:
            minR=min(minR,num)
            if num==h and k%4==3:
                assert s&1==0 and all(((s>>(1+i*k))% (1<<k)).bit_count()==k//4+1 for i in range(m))
    assert (minR,minV)==(h,L)
    if unique:assert unique==[42]
def check(m,k,arcs,col,closed=False):
    n=m*k+1
    outs=[set() for _ in range(n)];inc=[set() for _ in range(n)]
    classes=defaultdict(set)
    for j in range(n):classes[col[j]].add(j)
    for a,b in arcs:
        assert col[a]!=col[b]
        outs[a].add(b);inc[b].add(a)
    if closed:
        for j in range(n):assert len(classes[col[j]])==1 or any(classes[col[x]]<=outs[j] for x in outs[j])
        return len(classes)
    h,L,lo,hi=formula(m,k)
    T={j for j in range(n) if outs[j]}
    choosers=defaultdict(set)
    for a in T:
        options=[col[x] for x in outs[a] if classes[col[x]]<=outs[a]]
        choosers[rng.choice(options)].add(a)
    t=len(choosers);B=set();R=set();cost=0
    for c,A in choosers.items():
        C=classes[c];B.update(C);R.add(rng.choice(tuple(C)))
        assert A.isdisjoint(C) and min(len(A),len(C))==1
        assert all(inc[j] for j in C)
        cost+=len(A)*len(C)+1
    assert cost==len(B)+len(T)<=3*t+max(0,m-2)
    assert t>=h and len(classes)>=t+1 and len(classes)>=lo
    assert all(outs[j]&R for j in T) and all(a in T or b in T for a,b in arcs)
    assert len(T)>=L
    if t==h and k%4==3:assert cost<=3*t
    if len(classes)==t+1:
        assert all(a in B or b in B for a,b in arcs) and len(B)>=L
    return len(classes)
def constructions(m,k):
    h,L,lo,hi=formula(m,k);n=m*k+1
    depth=[0]+list(range(1,k+1))*m
    e=graph(m,k)
    R={j for j,d in enumerate(depth) if d%4==(0 if k%4 in [1,2] else 2)}
    assert len(R)==h
    arcs=[(a,b) if depth[a]%2 else (b,a) for a,b in e]
    colors=[j if j in R else -1-d%2 for j,d in enumerate(depth)]
    if (m,k)==(1,2):colors=[0,1,0]
    if (m,k)==(1,5):colors=[0,1,0,1,2,1]
    assert check(m,k,arcs,colors)==lo
    for z in range(4):
        if z==0:arcs=[(a,b) if b<=k else (b,a) for a,b in e]
        elif z==1:arcs=[(b,a) for a,b in arcs]
        else:arcs=[(a,b) if rng.getrandbits(1) else (b,a) for a,b in e]
        inc=[set() for _ in range(n)]
        for a,b in arcs:inc[b].add(a)
        S={j for j,A in enumerate(inc) if not A}
        F={j for j,A in enumerate(inc) if A=={0}}
        assert len(S)+len(F)>=m
        assert check(m,k,arcs,[-1 if j in S else -2 if j in F else j for j in range(n)])<=hi
        if z==0:assert check(m,k,arcs,[j if inc[j] else -1 for j in range(n)])==hi
        if z==1:assert check(m,k,arcs,[next(iter(A),-1) for A in inc])==hi
def closed_triples():
    # check simultaneously for all 2^18 orientations with bit sets
    e=graph(3,6);n=19
    size=1<<18;allm=(1<<size)-1
    masks=[(allm//((1<<(1<<i))+1))<<(1<<i) for i in range(18)]
    chosen=[0]*n;hits=[0]*n
    for i in range(1,19,3):
        a,b=e[i]
        chosen[a]=masks[i];chosen[b]=allm^masks[i]
    for i,(x,y) in enumerate(e):
        assert not (chosen[x]&chosen[y])
        hits[x]|=masks[i] & ~chosen[y]
        hits[y]|=~masks[i] & ~chosen[x]
    assert all(c&h==c for c,h in zip(chosen,hits))
    assert 19-6+2==15<3*(6-1)+2==17
for m in range(1,17):
    for k in range(1,16//m+1):subsets(m,k)
for m in range(1,6):
    for k in range(1,18):constructions(m,k)
for _ in range(60):constructions(rng.randint(1,20),rng.randint(1,40))
for pair in [(1,4097),(2,1001),(1000,1),(500,3)]:constructions(*pair)
for _ in range(2000):
    k=rng.getrandbits(512)+1;m=rng.getrandbits(512)+1
    for a in (1,2,m):formula(a,k)
    assert formula(1,2*k)[2:]==formula(2,k)[2:]
closed_triples()
print('Passed stress checks')
