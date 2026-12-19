"""Read earlier evidence, check scope and supply extra inputs to graph.cpp."""
import re
from pathlib import Path
from collections import Counter
base=Path('../../lemmaX/data')
def residual(M,n):
    return any(0<n-(1<<j)<6<<M and (n-(1<<j))%(2<<(M-j))==0
               for j in range(1,M) if (M-j)%4==2)
def generate():
    log=Counter()
    for m in [10,12,13,14]:
        rows={}
        for f in base.glob(f'mina_M{m}*.txt'):
            for line in f.read_text().splitlines():
                if not line or not line[0].isdigit(): continue
                n,M,a,b=map(int,re.match(r'(\d+) M=(\d+) .*?a=(\d+) P=(\d+)',line).groups())
                assert M==m and n not in rows
                rows[n]=(a,b)
                if m>=13 and 5*n<28<<M:log[a]+=1
        actual={n for n in range((5<<m)+1,7<<m) if residual(m,n)}
        print('M',m,'reported',len(rows),'missing',sorted(actual-rows.keys()),'extra',sorted(rows.keys()-actual))
        for n,(a,b) in rows.items(): yield m,n,a,b
    print('minimal a as recorded',log,sum(log.values()))
    for e in [3,4]:
        window={n:m for m in range(14) for n in range((5<<m)+1,min(51201,7<<m))
                if 4*n<25<<m and n%(2<<e)==1<<e}
        print('v2',e,'band total',len(window),'nonresidual',[n for n,m in window.items() if not residual(m,n)])
    for m in [3,4,7,8,11,12]:
        U=2**m
        yield m,5*U+(2 if m%2 else 4),3,U
if __name__=='__main__':
    with open('extra.dat','w') as out:
        for row in generate():print(*row,file=out)
