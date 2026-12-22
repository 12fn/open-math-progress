"""Arithmetic check of EXTENSION.md: enumerate every (k,|P|,r) resp. a allowed by the lemmas and evaluate the bounds, h=6..40."""
def ball(n,m): return n*m+1-m*(m-1)//2
def kraft_min(j):
    # exact integer minimum of sum l_i (l_i>=1) with sum 2^-(l_i-1) <= 1: greedy split of the shallowest leaf
    if j==1: return 1
    d=(j-1).bit_length(); lo=2**d-j          # lo words at depth d, rest at d+1 (Huffman shape shifted by one)
    return lo*d+(j-lo)*(d+1)
for j in range(1,3000): assert kraft_min(j)>=max(3*j-2,4*j-4)
for d in range(1,11):
    J=2**d
    for j in range(0,4*J+1): assert (kraft_min(j) if j else 0)-d*j>=2*j-J
def node(b,P):   # best excess for b symbols on P roots
    return max(b,3*b-2*P,4*b-4*P)
for h in range(6,41):
    M=2**(h-1)
    for q in range(1,h+1):
        if q==h and h<7: continue
        target=4*q if q<h else 4*h-1
        # first level h. k beyond 4q is trivial (excess>=b=q+k)
        for k in range(0,4*h+1):
            for r in range(0,k+1):
                if any(k<ball(h-1,m) for m in range(1,min(r,h-1)+1)): break
                b=q+k; e=node(b,k+r)
                if e<target:
                    assert (k,r)==(h,1) and e==target-1, (h,q,k,r,e)    # repaired by the connectivity penalty
        # first level h-1
        for a in range(1,4*h+1):
            n=h-1; nb=max([a]+[ball(n,m)-m for m in range(1,min(a,n)+1)])
            e=2*q-a+2*nb+(2 if a==1 else 0)
            assert e>=target,(h,q,a,e)
        for d in range(2,h): assert 2*q+2**d*(h-d)>=target
        assert M+q>=target
print('all cases ok')
