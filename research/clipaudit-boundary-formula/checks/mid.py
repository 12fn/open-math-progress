"""Program A, formula (7), blocks from 1000 to N0; a failed block is split in two. usage: mid.py PARITY N0 RATIO"""
import sys
from stair import *
ALMIN={0:Fr(44466,10**7),1:Fr(45963,10**7)}
end=int(sys.argv[1]); N0=int(sys.argv[2]); ratio=float(sys.argv[3]); fn='cert_mid_%d.txt'%end; open(out(fn),'w').close()
bl=[]; lo=1000+end
while lo<=N0:
    hi=min(int(lo*ratio)//2*2+end,N0+end); hi=max(hi,lo); bl.append((lo,hi,end)); lo=hi+2
print(len(bl),'blocks'); 
while bl:
    bad=run(bl,ALMIN[end],fn); print('failed',[(b[0],b[1:]) for b in bad],flush=True); bl=[]
    for (lo,hi,e),al,r in bad:
        assert lo<hi,('failure',lo,al,r)
        m=(lo+hi)//4*2+e
        if m>=hi: m=hi-2
        m=max(m,lo); bl+=[(lo,m,e),(m+2,hi,e)]
print('ALL OK')
