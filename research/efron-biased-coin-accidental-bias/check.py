"""Standalone exact verifier. No imports from the generator."""
import json
from pathlib import Path
import sys

class Rejected(ValueError):
    pass

def require(test, reason):
    if not test:
        raise Rejected(reason)

def direct_product(k, i, j):
    """20**40 E[T_i T_j], i < j. Integrate the last step first.

    On entry to the loop v[s] holds the scaled conditional expectation of
    the product of marked signs strictly AFTER trial t, given S_t=s.
    Unmarked suffixes integrate to one.
    """
    v = dict.fromkeys(range(-j,j+1,2), 20**(40-j))
    for t in range(j,0,-1):
        new = {}
        for s in range(1-t,t,2):
            plus = 10 if s == 0 else k if s < 0 else 20-k
            up = plus*v[s+1]
            down = (20-plus)*v[s-1]
            new[s] = up-down if t in (i,j) else up+down
        v = new
    return v[0]

def check(raw):
    cases = json.loads(raw)
    require(type(cases) is list and len(cases)==11, 'expected eleven biases')
    count = 0
    for k, records in enumerate(cases, 10):
        require(type(records) is list, 'expected a list of triples')
        weights = {}
        B = [[0]*41 for _ in range(41)]
        for triple in records:
            require(type(triple) is list and len(triple)==3 and
                    all(type(z) is int for z in triple), 'malformed triple')
            l,r,c = triple
            require(1 <= l <= r <= 40 and c > 0 and (l,r) not in weights,
                    'invalid interval, duplicate or nonpositive weight')
            weights[l,r] = c
            for a in range(l,r+1):
                for b in range(l,r+1):
                    B[a][b] += c
        D = (2*k-20)*20**39
        for a in range(1,41):
            require(B[a][a] == D, f'diagonal mismatch k={k}, row={a}')
            for b in range(a+1,41):
                require(B[a][b] == -direct_product(k,a,b), f'moment mismatch {k} {a} {b}')
        for n in range(2,41):
            for a in range(1,n+1):
                require(B[a][1] == B[a][2], 'first contrast failed')
                for b in range(a,n+1):
                    # Clip intervals to the prefix and compare with mixed differences.
                    c = (weights.get((a,b),0) if b<n else
                         sum(weights.get((a,r),0) for r in range(n,41)))
                    d = B[a][b]-B[a-1][b]
                    if b < n:
                        d -= B[a][b+1]-B[a-1][b+1]
                    require(d == c and c >= 0, 'prefix failure')
                    count += 1
                    if a==b and a>=3:
                        require(400*c >= 2*k*(20-k)*D, 'singleton lower bound')
                    if (a,b)==(1,2):
                        require(20*c >= k*D, 'first interval lower bound')
            for a in range(1,n,2):
                # B applied to the contrast on the pair starting at a.
                gap = B[a][a]-B[a][a+1]
                for b in range(1,n+1):
                    require(B[b][a]-B[b][a+1] == gap*((b==a)-(b==a+1)),
                            'pair contrast failed')
                if a==3:
                    require(400*gap == 2*k*(20-k)*D, 'second gap failed')
    require(count == 126269, 'coverage failure')
    return count

if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    print('PASS:',check(path.read_bytes()),'interval weights, covariance and contrast checks')
