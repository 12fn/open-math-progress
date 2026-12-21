import numpy as np
from my_formula import ratio_operator, binom
from my_dp import online, prophet_layer
MU={2:[1.23076148],3:[1.1506031,1.34646994],4:[1.16624926,1.09903319,1.4760005]}
RHO={2:0.62690128124715,3:0.68523537308737,4:0.72157438228418}
def build(k, laws_np, J):
    # laws_np: list of (n,p) one binomial per block
    laws=[binom(n,p,k) for n,p in laws_np]
    r,t,B,D=ratio_operator(laws,k)
    offs=[(t[k],1.0)]*k
    for j in range(k-1,0,-1):
        n,p=laws_np[j-1]; offs += [(t[j],p)]*n
    offs.append((float(J),1.0/J))
    return offs, r, B, D
for k in [2,3,4]:
    for n,J in [(16,100),(64,1000),(256,10**4),(1024,10**5),(4096,10**6)]:
        lp=[(n,m/n) for m in MU[k]]
        offs,r,B,D=build(k,lp,J)
        V=online(offs,k); P=prophet_layer(offs,k)
        print(f"k={k} n={n} J={J} len={len(offs)} V/P={V/P:.12f} formula B/D={r:.12f} V-B={V-B:.2e} V/P-rho={V/P-RHO[k]:.3e}",flush=True)
# their 6149-offer k=4 witness, independently in floats
n=2048; M=1024*n; nums=(1194,1125,1511)
offs,r,B,D=build(4,[(n,a/M) for a in nums],10**6)
V=online(offs,4);P=prophet_layer(offs,4)
print("their k=4 witness len",len(offs),"V/P=%.13f"%(V/P))
