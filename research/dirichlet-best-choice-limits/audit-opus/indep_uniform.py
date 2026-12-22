"""Exact 1-D Bellman recursion for shares of n iid U(0,1). State r = (sum still to come)/(current max).
Unnormalised weights: after i draws with m=n-i left, weight(s) = s^i f_m(s r), s=current max in (0,1), f_m = Irwin-Hall density.
A_i(r)=int s^i * [density of rest sum = s r, all <= s] ds = f_m(r)/n.
C_i(r)=int_0^min(1,r) C_{i+1}(r-u)du + int_0^{r-1} r^-(i+1)(1+q)^i max(A,C)_{i+1}(q) dq.
p_n=int_0^inf max(A_1,C_1)(r) dr."""
import numpy as np, sys
def run(n,h,Rmax):
    K=int(round(1/h)); N=int(round(Rmax/h)); x=(np.arange(N)+.5)*h   # midpoint cells, r in cell
    # f_m as cell averages: f_1=1 on (0,1)
    fs=[None,np.where(x<1,1.0,0.0)]
    # exact-ish: convolve with U(0,1) by cumulative sums
    for m in range(2,n):
        c=np.concatenate([[0],np.cumsum(fs[-1])])*h     # integral 0..jh
        F=lambda e: np.interp(e,np.arange(N+1)*h,c)
        fs.append(F(x)-F(np.maximum(x-1,0)))
    # i=n-1: one left with raw value s r: C = 1{r>1} int_0^{1/r} s^{n-1} ds
    C=np.where(x>1,np.exp(-n*np.log(x))/n,0.0)
    edges=np.arange(N+1)*h
    for i in range(n-2,0,-1):
        A1=fs[n-i-1]/n                    # A_{i+1}
        M=np.maximum(A1,C)
        c=np.concatenate([[0],np.cumsum(C)])*h
        F=np.interp(x,edges,c)-np.interp(np.maximum(x-1,0),edges,c)
        # second term: r^-(i+1) * int_0^{r-1}(1+q)^i M dq ; scale recursively to avoid overflow
        lg=i*np.log1p(x); 
        with np.errstate(divide='ignore'): l=np.log(M)+lg+np.log(h)
        cl=np.concatenate([[-np.inf],np.logaddexp.accumulate(l)])
        # value at r-1 (midpoint of cell j-K): log-linear interpolation between edges
        j=np.arange(N); G=np.full(N,-np.inf); jj=j[j>=K]-K
        G[K:]=np.logaddexp(cl[jj],l[jj]-np.log(2))
        C=F+np.exp(G-(i+1)*np.log(x))
    A1=fs[n-1]/n
    # C_1(r) = kappa r^-2 (1+O(1/r)) beyond Rmax: Richardson-corrected tail from C_1 at R and R/2
    k1=C[-1]*x[-1]**2; k2=C[N//2]*x[N//2]**2; k=2*k1-k2; b=(k1-k)*Rmax
    return h*np.maximum(A1,C).sum()+k/Rmax+b/(2*Rmax**2), h*np.sum(A1)
if __name__=="__main__":
    print("n=3 MC-free check below; p_n vs v_n vs 1/e=.367879")
    for n,R in ((2,200),(3,200),(5,100),(10,100),(20,150),(40,200),(80,300),(160,450),(320,800),(640,1400),(1280,2600)):
        for h in ((1/200,1/400) if n<100 else (1/200,)):
            print(n,h,run(n,h,R),flush=True)
