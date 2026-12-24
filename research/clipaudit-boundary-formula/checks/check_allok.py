"""Second program for 'formula (7) holds for all alpha>0' for even n<=350, odd 5<=n<=333, by program B: staircase in z. At z take b=F(n,z), r=riskB upper, need next z'>z with Q(z')>=r.
Ends when b^2>(n+e)/2 (crossing impossible)."""
import sys
from mpmath import mp
from progB import riskB
if not __debug__: sys.exit("run without -O")
mp.dps=50; Q=lambda z:mp.erfc(z/mp.sqrt(2))/2; ok=0
for n in [n for n in range(2,351) if n!=3 and not (n%2 and n>333)]:
    e=n%2; z=mp.mpf(0); step=mp.mpf('0.1')
    while True:
        b=mp.mpf(75)/1000*mp.log(n)+mp.mpf(7)/10*z+1; p=int(mp.floor(b*10**6))
        if 2*p*p>10**12*(n+e): break
        r=mp.mpf(riskB(n,e,p,40.)[1])*(1+mp.mpf(10)**-12); step*=2
        while not Q(z+step)>=r: step/=2; assert step>1e-9,(n,z,r/Q(z))
        z+=step
    ok+=1
print('n checked',ok); assert ok==340; print('ALL OK')
