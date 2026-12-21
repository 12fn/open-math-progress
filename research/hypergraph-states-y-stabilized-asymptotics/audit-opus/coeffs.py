# Check Eq. (2) of proof.md and bound (4) against coefficients computed directly from the state definition.
from math import comb
import mpmath as mp
mp.mp.dps=50
def direct(D,N):
    k=D//2+1; l=N//D; sg=(-1)**(l+1)
    # P(z)=2^{-N} sum_j C(N,j) s(j) (1+sg z)^{N-j}(1-sg z)^j ; expand exactly with integers
    A=[0]*(N+1)
    for j in range(N+1):
        w=comb(N,j)*(-1)**(comb(j,k)%2)
        # coefficients of (1+u)^{N-j}(1-u)^j
        for m in range(N+1):
            c=sum(comb(N-j,i)*comb(j,m-i)*(-1)**(m-i) for i in range(max(0,m-j),min(m,N-j)+1))
            A[m]+=w*c*sg**m
    return [mp.mpf(a)/2**N for a in A]
worst=0
for D,N in [(16,16),(16,32),(16,48),(32,32),(32,64)]:
    A=direct(D,N); a=mp.pi/D; J=range(1,D//2,2)
    even_ok=all(abs(A[m])<mp.mpf(10)**-40 for m in range(2,N,2))
    ends=(A[0],A[N])
    err=0
    for v in range(N//2):
        pred=(-1)**v*comb(N,2*v+1)*mp.mpf(2)/D*sum(mp.cos(j*a)**(N-2-2*v)*mp.sin(j*a)**(2*v) for j in J)
        err=max(err,abs(pred-A[2*v+1]))
    # v_m and bound (4)
    vm={m:abs(A[m])/mp.sqrt(comb(N,m)) for m in range(1,N,2)}
    tot=sum(x**2 for x in vm.values())
    b=A[1]/mp.sqrt(N); d=-A[3]/mp.sqrt(N)**3
    sym=max(abs(vm[m]-vm[N-m]) for m in vm)
    print(f"D={D} N={N} even-interior-zero={even_ok} P(0)={mp.nstr(ends[0],8)} [z^N]={mp.nstr(ends[1],8)} max|eq2 err|={mp.nstr(err,3)} "
          f"sum v_m^2={mp.nstr(tot,12)} max|v_m-v_(N-m)|={mp.nstr(sym,3)} b={mp.nstr(b,8)} d={mp.nstr(d,8)} b^2+6d^2={mp.nstr(b*b+6*d*d,8)} signs_alt={all((A[2*v+1]>0)==(v%2==0) for v in range(N//2))}")
