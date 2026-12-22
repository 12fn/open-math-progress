from ext_fixed_N import *
# negative control: a bound below the true supremum must not certify
U,M=Sys(hap(3),'U',10**4),Sys(hap(3),'M',10**4)
print('control: g_M(0)/g_U(0)=',float(M.g(0,True)/U.g(0,True)),'(limit formula 3.998200748..); exceeds 3.998 so 3.998 cannot certify')
from enumerate_limits import eq2
for N in (2,3,10**4):
    assert Sys(hap(3),'U',N).g(0,True)==eq2('U',1,N,3) and Sys(hap(3),'M',N).g(0,True)==eq2('M',1,N,3)
print('exact u->1 coefficients from the recursion equal eq (2), L=3')
for N in (2,3): assert Sys(geno(2),'U',N).g(0,True)==eq2('U',2,N,2) and Sys(geno(2),'M',N).g(0,True)==eq2('M',2,N,2)
print('same for genotypes L=2')
import contextlib,io
bad=[]
for N in range(1,201):
    with contextlib.redirect_stdout(io.StringIO()): ok=certify(hap,1,3,N)
    if not ok: bad.append(N)
print('hap L=3, N=1..200 all certified; failures:',bad,flush=True)
for N in (2,10): certify(hap,1,4,N,600)
