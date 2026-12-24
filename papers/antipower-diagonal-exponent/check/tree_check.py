"""Two small examples of the construction in Section 4, far below the range r >= 2^32 of the theorem.
Our own program, not a referee's."""
from itertools import accumulate
from random import Random

def tree(h):
    return tree(h-1)+[h]+tree(h-1) if h else [0]

def example(r,a,E,H,F,seed):
    rng=Random(seed)
    pieces=[]
    levels=tree(H)*F
    for h in levels:
        p=a*4**h
        phase=rng.randrange(p)
        pieces.append('0111110'+''.join('1' if i%a==0 or i%p==p-1 else '0'
                          for i in range(phase,phase+E*p-7)))
    word=''.join(pieces)
    n=len(word)
    starts=list(accumulate(map(len,pieces),initial=0))[:-1]
    assert [i for i in range(n) if word.startswith('11111',i)]==[x+1 for x in starts]
    for i in range(len(levels)):
        for j in range(i+1,len(levels)+1):
            sub=levels[i:j]
            assert sub.count(max(sub))<=F
    count=0
    for b in range(1,n//r+1):
        for i in range(n-r*b+1):
            blocks=[word[t:t+b] for t in range(i,i+r*b,b)]
            assert 1<len(set(blocks))<r, (r,a,E,H,F,seed,i,b,len(set(blocks)))
            count+=1
    print('r,a,E,H,F,seed',r,a,E,H,F,seed,'length',n,'windows',count)
for r in (64,96):
    example(r,4,4,2,4,11)
