"""Direct finite checks of two further examples, independent of residue arguments."""
from itertools import product, combinations
from pathlib import Path
from math import prod,gcd
from bisect import bisect_left
import json

def need(p, msg):
    if not p: raise ValueError(msg)

def verify(item):
    sizes,base,k = item['sizes'],item['base'],item['steps']
    a,b,c = sizes
    need(all(type(n) is int and n>0 for n in sizes+base+[k]),'parameters')
    need(all(gcd(i,j)==1 for i,j in combinations(sizes,2)),'coprimality')
    q = prod(sizes)
    weights = [q//n for n in sizes]
    need(sum(base)==q,'partition')
    need(weights[0]+weights[1]+(c-1)*weights[2]==q-1,'loser')
    # Binary search in the exact sorted list of all attainable block scores.
    scores = sorted(i*weights[0]+j*weights[1]+l*weights[2]
        for i,j,l in product(*(range(n+1) for n in sizes)))
    m = len(base)
    def cuts(w):
        return [bisect_left(scores,q-sum(x*y for x,y in zip(bits,w)))
                for bits in product([0,1],repeat=m)]
    reference = cuts(base)
    rows = set()
    for v in product(range(k+1),repeat=m-1):
        w = tuple(x+y for x,y in zip(base,(*v,-sum(v))))
        need(min(w)>0 and sum(w)==q,'total')
        need(cuts(w)==reference,'different winners')
        rows.add(w)
    need(len(rows)==(k+1)**(m-1),'duplicates')
    # Look for distinguishing backgrounds made entirely of block voters.
    w = base+weights
    for i,j in combinations(range(m+3),2):
        def witness():
            for r in product(*(range(n+1-int(h in (i,j))) for h,n in enumerate(sizes,m))):
                total = sum(x*y for x,y in zip(weights,r))
                if (total+w[i]>=q)!=(total+w[j]>=q):
                    return True
            return False
        need(witness(),'no witness')
    return sum(sizes)+m,m+3,q,len(rows)

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('extras.json').read_text())
    need(len(data)==2,'missing example')
    for d,expected in zip(data,[(44,5,2184,5),(114,7,39270,27)]):
        result=verify(d)
        need(result==expected,'example mismatch')
        print('PASS (voters, types, quota, certified rows)',result)
        changed=d['base'].copy()
        changed[0]+=100
        changed[-1]-=100
        try: verify(dict(d,base=changed))
        except ValueError as ex:
            need(str(ex)=='different winners','unexpected rejection')
            print('Rejected sum-preserving mutation:',ex)
        else: raise RuntimeError('mutation survived')
