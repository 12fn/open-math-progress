# Tight positive control: columns of the [23,4,17]_7 witness (planes <= 6). Drop one column, project from another
# column P (after a basis change sending P to e4); the lift search with BOUND=6 must find the real lift.
import itertools, sys
rows=[list(map(int,l.strip())) for l in open('../cert/G') if l.strip()]
cols=[tuple(rows[i][j] for i in range(4)) for j in range(23)]
inv=[0,1,4,5,2,3,6]
def rank(vs):
    M=[list(v) for v in vs]; r=0
    for c in range(len(M[0])):
        piv=next((i for i in range(r,len(M)) if M[i][c]),None)
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]; iv=inv[M[r][c]]; M[r]=[x*iv%7 for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[(x-f*y)%7 for x,y in zip(M[i],M[r])]
        r+=1
    return r
dep=[t for t in itertools.combinations(range(23),3) if rank([cols[i] for i in t])<3]
print('dependent triples', len(dep), file=sys.stderr)
out=[]
for P in range(23):
    for drop in range(23):
        if drop==P: continue
        rest=[j for j in range(23) if j not in (P,drop)]
        if any(P in t and drop not in t for t in dep): continue  # projection must be injective
        # basis change: find 3 vectors completing cols[P] to a basis, matrix B=[b1 b2 b3 P], use B^{-1}
        E=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
        for trip in itertools.combinations(E,3):
            if rank(list(trip)+[cols[P]])==4: break
        B=[list(v) for v in trip]+[list(cols[P])]  # rows = basis vectors
        # solve coordinates: c = sum_k z_k B_k ; z = c * B^{-1}
        import copy
        # invert 4x4 (rows basis) by gaussian elimination on [B^T | I]
        A=[[B[k][i] for k in range(4)]+[1 if i==j else 0 for j in range(4)] for i in range(4)]
        for c in range(4):
            piv=next(i for i in range(c,4) if A[i][c]); A[c],A[piv]=A[piv],A[c]
            iv=inv[A[c][c]]; A[c]=[x*iv%7 for x in A[c]]
            for i in range(4):
                if i!=c and A[i][c]: f=A[i][c]; A[i]=[(x-f*y)%7 for x,y in zip(A[i],A[c])]
        Minv=[row[4:] for row in A]
        z=[[sum(Minv[i][j]*cols[r][j] for j in range(4))%7 for i in range(4)] for r in rest]
        assert all(any(v[:3]) for v in z)
        out.append(z)
        break
    if len(out)>=3: break
print(len(out))
for z in out:
    for v in z: print(*v[:3])
