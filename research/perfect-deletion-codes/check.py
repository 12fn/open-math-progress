"""Standalone verification from the deletion definition. Run from project root."""
from itertools import combinations, product
from pathlib import Path
from collections import Counter

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def verify(n,q,m,words):
    require(len(words)==m and len(set(words))==m,'cardinality')
    available=set(product(range(q),repeat=2))
    histogram=Counter()
    for w in words:
        require(len(w)==n and all(type(x)==int and 0<=x<q for x in w),'word')
        ball={tuple(x for k,x in enumerate(w) if k not in gone)
              for gone in combinations(range(n),n-2)}
        require(ball <= available,'collision')
        available.difference_update(ball)
        histogram[len(ball)]+=1
    require(not available,'missing pair')
    return sorted(histogram.items())

def check_file(n,q,m):
    words=[tuple(map(int,row.split())) for row in Path(f'cert/{n}-{q}-{m}').read_text().splitlines()]
    print(n,q,m,verify(n,q,m,words))
    bad=[words[:-1],words+words[:1],[(q,)+words[0][1:]]+words[1:]]
    if q>1:
        w=max(words,key=lambda w:len(set(w)))
        altered=words.copy()
        altered[words.index(w)]=(w[0],)*n
        bad.append(altered)
        if m>1:
            bad.append([words[1]]+words[1:])
            # Force an overlap while retaining m distinct in-range words.
            a,b=words[1][:2]
            new=next((a,b)+t for t in product(range(q),repeat=n-2) if (a,b)+t not in words)
            bad.append([new]+words[1:])
    for test in bad:
        try: verify(n,q,m,test)
        except ValueError: continue
        raise RuntimeError('accepted mutation')
    return len(bad)

def verify_frame(g,rows):
    q=5*g
    require(len(rows)==(g-1)//2,'frame size')
    todo={(a,b) for a,b in product(range(q),repeat=2) if (a-b)%g}
    for w in rows:
        require(len(w)==len(set(w))==5 and all(0<=x<q for x in w),'frame word')
        for i in range(q):
            for a,b in combinations(w,2):
                e=((a+i)%q,(b+i)%q)
                require(e in todo,'bad edge in frame')
                todo.remove(e)
    require(not todo,'frame omission')

def frames():
    for g,file in [(7,'frame7'),(9,'frame')]:
        rows=[tuple(map(int,row.split())) for row in Path('cert',file).read_text().splitlines()]
        verify_frame(g,rows)
        print('valid frame with',g,'groups')
        for bad in (rows[:-1],rows[1:]+rows[1:2],[(0,1,2,3,4)]+rows[1:]):
            try: verify_frame(g,bad)
            except ValueError: continue
            raise RuntimeError('accepted frame mutation')
        print('3 frame mutations rejected')

if __name__=='__main__':
    targets=[(4,19,62),(4,34,196)]
    for q,(a,b) in enumerate([(1,1),(1,2),(2,3),(3,4),(4,7),(5,8),(7,10),(8,12),(9,15)],1):
        targets.extend((5,q,m) for m in range(a,b+1))
    total=sum(check_file(*x) for x in targets)
    print(total,'code mutations rejected')
    frames()
