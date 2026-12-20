"""Verify the local facts used for arbitrary enlargements of the odd templates."""
from check import check

def need(ok):
    if not ok:raise ValueError("odd template")

def slots(b,m):
    for i in range(b):yield i,b+i
    for x in range(m):
        for i in range(2*b):yield i,2*b+x

def verify(B,M,d,mode,data):
    b,m=B,M
    d0=m-b
    need(m>b and m%2 and b>=3 and b%2 and d==d0&-d0 and mode in (0,1))
    coarse,ranks=data
    edges=list(slots(b,m))
    q=len(edges);w=(2*m+1)*d
    need(len(ranks)==d*q and len(coarse)==q)
    need(all(type(x)==int for x in coarse+ranks))
    sums=[0]*(2*b+m)
    buckets={i:[] for i in range(-b//2+1,b//2+1)}
    for k,(i,j) in enumerate(edges):
        u=coarse[k]
        sums[i]+=u;sums[j]+=u
        need(u in buckets)
        buckets[u].extend(ranks[k::q])
    for vs in buckets.values():need(sorted(vs)==list(range(1-w,w,2)))
    H=b*(2*b-m-1)//2
    need(sums==[H]*b+[-H]*b+[0]*m)
    low=b//d
    for c in range(d):
        z=low+(c<b%d)
        E=[0]*(2*b+m)
        for k,(i,j) in enumerate(edges):
            v=ranks[c*q+k]
            E[i]+=v;E[j]+=v
        U=2*(b-(2*low+1-z))-m-1
        V=2*((m-b)//d+2*low+1-b)+m+1
        need(E==[U]*b+[V]*b+[-2*z+mode*(-1)**c*2*w]+[-2*z]*(m-1))
    if mode:
        for k in [0,1,b,b+1,2*b,2*b+1]:
            old=ranks[k::q]
            new=[x+(-1)**c*w*(1 if k<b else -1) for c,x in enumerate(old)]
            need(sorted(old)==sorted(new))

def run(records,wide):
    R=records('slab')
    keys={tuple(t[:4]) for t in R}
    need(len(keys)==len(R))
    for z in R:verify(*z)
    for b,m,d,t in keys:need((b,m,d,1-t) in keys)
    x=R[0]
    x[-1][0][0]+=1
    try:verify(*x)
    except ValueError:pass
    else:raise RuntimeError("mutated block accepted")
    import odd
    for b,m,d,t in keys:
        for h in ([1+t,3+t,5+t] if wide else [3+t]):
            check(h*d,b,m,odd.three(h*d,b,m),3)
    print("Verified",len(keys)//2,"pairs of odd-m templates.")
