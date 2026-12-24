"""Gaps: for alpha=1/500 formula (7) fails at n=2352 and n=2354 and holds at n=2356. Whole numbers only for the risk: count() of exactfail.py counts the
arrangements in which the lead reaches (p/10^6)*sqrt(t). 'fails': p/10^6 is above F, so the risk is above alpha for both readings (> and >=).
'holds': p/10^6 is at most F, so the risk is at most alpha for both readings. The bounds for F are Fup and Flow9 of ranges.py (interval arithmetic).
Not part of verify.sh. Run it on its own: python3 gap2356.py (needs mpmath; under a minute)."""
import sys
from fractions import Fraction as Fr
from exactfail import count,brute
from ranges import Fup,Flow9
if not __debug__: sys.exit("run without -O")
for n in (6,8,10,12):
    for p in (10**6,1200000,1500000,1700000,2100000): assert count(n,p)[0]==brute(n,p),(n,p)
al=Fr(1,500)
for n,fails in ((2352,True),(2354,True),(2356,False)):
    up,low=Fup(n,al),Flow9(n,al); assert 0<=up-low<1000,(n,up,low)      # units 1e-9
    p=-(-up//1000) if fails else low//1000                               # units 1e-6
    a,b=count(n,p); r=Fr(a,b)/al
    assert (p*1000>=up and r>1) if fails else (p*1000<=low and r<=1),(n,p,float(r))
    print('n=%d alpha=1/500: %.9f <= F <= %.9f, threshold %d/10^6 is %s F, exact risk / alpha = %.7f: formula (7) %s'
          %(n,low/1e9,up/1e9,p,'above' if fails else 'at most',float(r),'fails' if fails else 'holds'),flush=True)
print('ALL OK')
