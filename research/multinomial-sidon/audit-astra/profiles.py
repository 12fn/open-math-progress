from pathlib import Path
import re

for n in (17,18,19,20):
    N=len(Path(f'values{n}').read_text().splitlines())
    raw=Path(f'replay/certs/{n}.ub').read_bytes()
    assert re.fullmatch(rb'(?:[1-9][0-9]*\n)+',raw)
    a=[0,*map(int,raw.splitlines())]
    assert len(a)==N+1 and all(y-x in (0,1) for x,y in zip(a,a[1:]))
    b=[0]+[i for i in range(1,N+1) if a[i]>a[i-1]]+[N+1]
    assert len(b)==a[-1]+2
    # At step k the inclusive/exclusive top search range is [b[k-1],b[k]-1).
    widths=[j-i-1 for i,j in zip(b,b[1:])]
    print(n,'N',N,'U',a[-1],'steps',len(widths),'nonempty',sum(t>0 for t in widths),
          'last thresholds',b[-3:],'last width',widths[-1])
