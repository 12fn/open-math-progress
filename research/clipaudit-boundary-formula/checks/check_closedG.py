"""Second check of the closed end b=G>=11 (proof.md section 9 (iii)): plain 40-digit evaluation of D on a grid of (u=lnln n, z), without the monotonicity argument: n from 100 to ln ln n=40, z from 0 to 60, b>=11. A grid check, not a proof."""
import sys
from mpmath import mp
if not __debug__: sys.exit("run without -O")
mp.dps=40; m=(mp.inf,); k=0; u0=mp.log(mp.log(100))
for i in range(0,193):
    u=u0+mp.mpf(i)/5; j=0
    while j<=1200:
        z=mp.mpf(j)/20; j+=1; b=mp.mpf(1)/4+mp.mpf(7)/10*u+mp.mpf(55)/100*z+z*z/20
        if b<11: continue
        D=b*b/2-mp.mpf(1)/2-mp.log(b*mp.exp(u)/4+1)+mp.log(mp.erfc(z/mp.sqrt(2))/2); assert mp.isfinite(D) and D>0,(u,z); k+=1; m=min(m,(D,u,z))
print('points',k,'smallest D %s at lnln n=%s z=%s'%tuple(mp.nstr(x,6) for x in m)); assert k==224115 and mp.nstr(m[0],6)=='9.69783'; print('ALL OK')
