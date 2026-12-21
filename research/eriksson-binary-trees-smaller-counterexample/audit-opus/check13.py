from itertools import combinations_with_replacement as cwr
import sys
line=[l for l in open('trees19.txt') if l.startswith('13 ((((L,L),(L,L)),(L,L)),L)')][0].split()
par=[-1]+list(map(int,line[2:])); n=13
print('parents',par)
assert all(par.count(v) in (0,2) for v in range(n))
def col(w):
    a=[0]*4
    for c in range(1,n):
        a[2*((w>>par[c])&1)+((w>>c)&1)]+=1
    return tuple(a)
cols=sorted(set(col(w) for w in range(1<<n)))
add=lambda *c: tuple(map(sum,zip(*c)))
for tgt in [add((0,0,7,5),(1,3,8,0),(1,3,8,0)), add((0,8,3,1),(0,8,3,1),(5,7,0,0))]:
    poss=[c for c in cols if all(x<=y for x,y in zip(c,tgt))]
    fib=[m for m in cwr(poss,3) if add(*m)==tgt]
    print(tgt, fib)
    # labelings for the columns
    for m in fib:
        for c in set(m):
            print('   col',c,'witness word',[format(w,'013b')[::-1] for w in range(1<<n) if col(w)==c][:2])
