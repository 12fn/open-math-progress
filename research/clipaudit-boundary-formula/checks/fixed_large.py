"""alpha=1/500 and 1/1000, n>10^6: no failure. Bridge risk (dpA) in blocks up to T0=4194304, then free walk + Lemma 5 until b>=4.5; closed end in proof.md section 7."""
import sys
from ranges import *
from large import risk,T0
from stair import Flow
for al in (Fr(1,500),Fr(1,1000)):
    for e in (0,1):
        lo=10**6+e; w=0
        while lo<=5300000:
            hi=int(lo*1.15)//2*2+e; r=Fr(one(hi,e,Flow9(lo,al),'U')); assert r<=al,(lo,hi,float(r)); w=max(w,float(r/al)); lo=hi+2
        print(al,'parity',e,'bridge blocks to',lo-2,'worst',w,flush=True)
    n=T0; w=0
    while Flow(n,al)<4500000:
        n2=n*112//100; r=risk(Flow(n,al),n2)
        if n>=4900000: assert r<=al,(n,float(r)); w=max(w,float(r/al))
        n=n2
    print(al,'free-walk blocks: worst',w,'b>=4.5 from n=%.3e'%n,flush=True)
    assert w<1
print('ALL OK')
