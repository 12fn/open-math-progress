"""Construct game DAGs by minimax, using affine coordinates."""
import gzip
import sys
from functools import lru_cache
from pathlib import Path


def neighborhoods(q):
    n = q*q+q+1
    sets = [1 << i for i in range(2*n)]
    for x in range(q):
        for m in range(q):
            # Order 4 uses the polynomial basis (1, a), a^2=a+1.
            mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))[x][m] if q==4 else m*x
            for b in range(q):
                y = mul ^ b if q==4 else (mul+b)%q
                u = 1+x*(q+1)+1+y
                v = n+1+m*(q+1)+1+b
                sets[u] |= 1<<v
                sets[v] |= 1<<u
    for i in range(n):
        if i==0:
            adj = [0]+[1+x*(q+1) for x in range(q)]
        else:
            x,r = divmod(i-1,q+1)
            adj = [1+x*(q+1)]
            if not r:
                adj = [0]+[2+x*(q+1)+b for b in range(q)]
        for j in adj:
            sets[i] |= 1<<(n+j)
            sets[n+j] |= 1<<i
    return sets


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def generate(q):
    N = neighborhoods(q)
    adj = [list(bits(w)) for w in N]
    n = len(N)//2
    initial = (1 << (2*n))-1
    moves = {}

    @lru_cache(None)
    def can(u, k):
        if u.bit_count()<=k:
            return True
        if not k:
            return False
        def score(i):
            gains = [(N[j] & u).bit_count() for j in adj[i]]
            return min(gains), sum(gains)
        counters = {}
        for i in sorted(bits(u),key=score,reverse=True):
            for j in adj[i]:
                if not can(u & ~N[j],k-1):
                    counters[i] = j
                    break
            else:
                moves[u,k] = i
                return True
        if q==2:
            moves[u,k] = counters
        return False

    def extract(u,k,lower):
        if (u,k) in used or (not k if lower else u.bit_count()<=k):
            return
        a = moves[u,k]
        used[u,k] = ' '.join(str(a[i]) for i in bits(u)) if lower else str(a)
        for j in (a.values() if lower else adj[a]):
            extract(u & ~N[j],k-1,lower)

    for lower in ([False,True] if q==2 else [False]):
        k = n+int(q==2)-int(lower)
        if can(initial,k)==lower:
            raise ValueError(q)
        used = {}
        extract(initial,k,lower)
        name = f"q{q}-{'lower' if lower else 'upper'}.txt.gz"
        path = Path(__file__).parent/'certificates'/name
        with path.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb',mtime=0) as f:
            for (u,r),a in used.items():
                f.write(f'{u:x} {r} {a}\n'.encode('ascii'))
        print(name,len(used),flush=True)


if __name__=='__main__':
    for q in map(int, sys.argv[1:]):
        generate(q)
