"""Construct tests in the original arguments, not via the Hecke shifts."""
from collections import Counter
from pathlib import Path
import csv
import subprocess
import sys

here = Path(__file__).resolve().parent
primes = (7,11,19,23,31)
def tests():
    for p in primes:
        assert p>3 and p%4==3 and all(p%d for d in range(2,p))
        for k in (0,1):
            q = p**(2*k)
            assert (q-1)%12 == (p*p*q-1)%12 == 0
            for n in range(2):
                for r in range(1,p):
                    N = 2*p**(2*k+2)*n + 2*p**(2*k+1)*r + (p**(2*k+2)-1)//6
                    if p==11:
                        yield '6.1',p,k,n,r,N,16,0
                    yield '6.2',p,k,n,r,N,64,0
            for n in range(16):
                N = 2*q*n + (q-1)//6
                yield '6.3',p,k,n,None,N,64,(p*p+3*p+3)**k

def main():
    cases = list(tests())
    assert all(N%2==0 for *_,N,mod,c in cases)
    ts = sorted(set(range(257)) | {N//2 for *_,N,mod,c in cases})
    path = here/'counts.txt'
    if sys.argv[1:] != ['--reuse']:
        with path.open('w') as f:
            subprocess.run([here/'count'],input='\n'.join(map(str,ts))+'\n',
                           text=True,check=True,stdout=f,cwd=here)
    vals = {}
    for ln in path.read_text().splitlines():
        t,l,a = map(int,ln.split())
        assert t not in vals and 0<=l<64 and 0<=a<64
        vals[t] = l,a
    assert sorted(vals)==ts
    print(len(vals),'distinct half-arguments with cross-check prefix; max N',2*max(vals))
    stats = {}
    with (here/'tests.csv').open('w') as f:
        out = csv.writer(f,lineterminator='\n')
        out.writerow(['conjecture','p','k','n','r','N','mod','L_lhs','L_rhs','A_lhs','A_rhs'])
        for label,p,k,n,r,N,mod,c in cases:
            w = stats.setdefault((label,p,k),Counter())
            w['trials'] += 1
            row = []
            for i,key in enumerate(('literal_fail','product_fail')):
                lhs,rhs = vals[N//2][i]%mod,c*vals[n][i]%mod
                row.extend([lhs,rhs])
                w[key] += int(lhs!=rhs)
            out.writerow([label,p,k,n,r,N,mod,*row])
    print('conj p k trials literal_fail product_fail')
    for key in sorted(stats):
        print(*key, *stats[key].values())
    totals=sum(stats.values(),Counter())
    print('totals',*(totals[k] for k in ('trials','literal_fail','product_fail')))
    assert not totals['product_fail']

if __name__=='__main__':
    main()
