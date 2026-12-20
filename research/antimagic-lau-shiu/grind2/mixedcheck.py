"""Verify affine colours, block permutations and the half adjustments exactly."""
from check import check

def need(ok):
    if not ok:raise ValueError("mixed template")

def verify(b,m,A,L,e,G,R):
    p=b*(2*m+1)
    need(m%2==1 and m>b>=3 and b%2==1 and A%2==0 and e in (0,1))
    need(len(G)==len(R)==A*p and A*p%L==0)
    need(all(type(x) is int for x in G+R))
    n=A*p//L
    allranks=[(g,j) for g in range(L) for j in range(1-n,n,2)]
    need(sorted(zip(G,R))==allranks)
    for pos in (0,1,b,b+1,2*b,2*b+1):
        original=[];shifted=[]
        for c in range(A):
            k=c*p+pos
            delta=2*((n+pos%b)//2)*(-1)**c*e
            original.append((G[k],R[k]))
            shifted.append((G[k],R[k]+(delta if pos<b else -delta)))
        need(sorted(original)==sorted(shifted))
    functions=set()
    for c in range(A):
        # Coefficients of h, constants of twice each vertex sum after enlargement.
        slope=[0]*(2*b+m);constant=[0]*(2*b+m)
        for j in range(p):
            i=c*p+j
            if j<b:s,t=j,b+j
            else:s,t=(j-b)%(2*b),2*b+(j-b)//(2*b)
            for v in (s,t):
                slope[v]+=(2*G[i]+1)*n
                constant[v]+=1+R[i]
        constant[2*b]-=2*n*e*(-1)**c
        if m<2*b:
            for v in range(2*b+m):
                degree=m+1 if v<2*b else 2*b
                slope[v]=2*degree*A*p-slope[v]
                constant[v]=2*degree-constant[v]
        sums=list(zip(slope,constant))
        need(len(set(sums[2*b:]))==1)
        for i in range(b):
            need(len({sums[i],sums[b+i],sums[2*b]})==3)
        functions.update(sums)
    need(len(functions)==3)
    for s,t in functions:
        for u,v in functions:
            if s!=u:
                # A coincidence at h could only occur at (v-t)/(s-u).
                d,r=divmod(v-t,s-u)
                need(r!=0 or d<=0 or d%2==e)

def run(records,wide):
    arrays=records("mixed")
    for z in arrays:verify(*z)
    keys={tuple(z[:5]) for z in arrays}
    need(len(keys)==len(arrays)==len({(b,m,A,e) for b,m,A,L,e in keys}))
    need({(b,m,A,e) for b,m,A,L,e in keys}>={(9,11,2,t) for t in (0,1)}|{(15,19,4,t) for t in (0,1)}|{(21,27,2,t) for t in (0,1)})
    import mixed
    for b,m,A,L,e in keys:
        for h in ([1+e,3+e,5+e] if wide else [3+e]):
            check(A*h,b,m,mixed.three(A*h,b,m),3)
    bad=arrays[0]
    bad[-1][0]+=2
    try:verify(*bad)
    except ValueError:pass
    else:raise RuntimeError('mutated mixed template accepted')
    print("Verified",len(arrays),"mixed templates and all affine colour identities.")
