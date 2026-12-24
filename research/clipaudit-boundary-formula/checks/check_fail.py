"""Second program for cert_fail.txt: progB lower bounds and mpmath erfc; no gaps are allowed, the first n must be 354 (even) and 335 (odd), and the blocks must reach 30000.
With the argument upto=N only blocks that start at n<=N are checked."""
import sys
from fractions import Fraction as Fr
from mpmath import mp
from progB import riskB
from files import data
if not __debug__: sys.exit("run without -O")
mp.dps=50; TOP=int(sys.argv[1][5:]) if len(sys.argv)>1 else 30000; L=[l.split() for l in data('cert_fail.txt')]; L=[l for l in L if int(l[0])<=TOP]
for e in (0,1):
    R=[(int(a),int(b),int(p),Fr(al)) for a,b,x,p,al in L if int(x)==e]; gaps=[]; nx=None; mn=9
    for lo,hi,p,al in R:
        if nx is not None and lo!=nx: gaps.append((nx,lo-2))
        nx=hi+2; assert lo%2==hi%2==e and 2*10**12<p*p
        a=mp.mpf(al.numerator)/al.denominator; zz=(mp.mpf(p)/10**6-1-mp.mpf(75)/1000*mp.log(hi))/mp.mpf('0.7')   # F(hi,alpha)<p/10^6 iff alpha>Q(zz)
        assert a>mp.erfc(zz/mp.sqrt(2))/2*(1+mp.mpf(10)**-12); assert Fr(riskB(lo,e,p,14.5)[0])>al,(lo,p)
    assert nx>TOP; print('parity',e,'first',R[0][0],'gaps',gaps,'covered to',nx-2,'alphas between',float(min(r[3] for r in R)),float(max(r[3] for r in R)))
    assert not gaps and R[0][0]==(354,335)[e],('gaps',gaps,'first',R[0][0])
print('ALL OK')
