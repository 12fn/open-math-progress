"""Cross-check for PROOF.md, Section 5. Python 3.10+, no dependencies.

Every self-adjoint binary 4 x 4 map preserves an isotropic plane.
"""

def pairing(x,y):
    return ((x&((y>>2)|((y&3)<<2))).bit_count())%2

def check_planes():
    # Enumerate every self-adjoint a by forming a=J times a symmetric
    # binary matrix, where J exchanges the two halves of a label.
    planes={tuple(sorted((x,y,x^y))) for x in range(1,16)
            for y in range(1,x) if not pairing(x,y)}
    assert len(planes)==15
    slots=[(i,j) for i in range(4) for j in range(i,4)]
    counts={}
    for mask in range(1024):
        rows=[0]*4
        for k,(i,j) in enumerate(slots):
            if (mask>>k)&1:
                rows[i]|=1<<j
                rows[j]|=1<<i
        a=[sum((((v&rows[i]).bit_count())%2)<<((i+2)%4) for i in range(4))
           for v in range(16)]
        assert all(pairing(a[x],y)==pairing(x,a[y])
                   for x in range(16) for y in range(16))
        n=sum(all(a[x]==0 or a[x] in plane for x in plane) for plane in planes)
        assert n>0
        counts[n]=counts.get(n,0)+1
    assert sum(counts.values())==1024
    print('Invariant plane count to number of self-adjoint maps:',sorted(counts.items()))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check_planes()
