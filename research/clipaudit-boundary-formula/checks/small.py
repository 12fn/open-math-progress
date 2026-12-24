"""Program A, formula (7), every n<=1000: writes cert_small.txt (to build/out)."""
from stair import *
ALMIN={0:Fr(44466,10**7),1:Fr(45963,10**7)}
open(out('cert_small.txt'),'w').close()
bl=lambda e:[(n,n,e) for n in range(1,1001) if n%2==e]
for e in (0,1):
    bad=run(bl(e),ALMIN[e],'cert_small.txt'); print('parity',e,'failed:',bad)
    assert [b[0][0] for b in bad]==([],[1,3])[e]          # the exceptions of Theorem 1
print('ALL OK')
