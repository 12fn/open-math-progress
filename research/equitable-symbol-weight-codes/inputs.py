"""Check auxiliary seed claims from proof.md independently of all constructors."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
from copy import deepcopy

def require(b):
    if not b: raise ValueError('seed invariant')

def test(name,check,data,corrupt):
    check(data)
    bad=deepcopy(data)
    corrupt(bad)
    try: check(bad)
    except ValueError: print(name,'passed and rejected mutation')
    else: raise RuntimeError(name+' accepted mutation')

def rows(f):
    return [list(map(int,line.split())) for line in Path('seeds/'+f+'.txt').read_text().splitlines()]

def field(B):
    require(all(p%i for i in range(2,p)) and 0<c<p and len(B)==5)
    if p==31: require(B==[x for x in range(p) if x**5%p==1])
    K={pow(x,5,p) for x in range(1,p)}
    for a in (0,c):
        require(sorted((b-a)*k%p for k in K for b in B)==list(range(1,p)))
    require(Counter((x-y)*k%p for x,y in permutations(B,2) for k in K)==Counter({i:4 for i in range(1,p)}))
    require(len({tuple(sorted((b*k+t)%p for b in B)) for k in K for t in range(p)})==len(K)*p)

for p,c,B in [(31,11,[1,2,4,8,16]),(61,52,[1,33,5,16,8])]:
    test('field'+str(p),field,B,lambda b:b.__setitem__(1,b[0]))

for q in (12,13):
    test('power'+str(q),lambda d:require(len(d)==7 and all(sorted(x)==list(range(2*q+1)) for x in d)),
         rows('power'+str(q)), lambda d:d[0].__setitem__(1,d[0][0]))

def affine(pair):
    P,T=pair
    require(sorted(P)==list(range(25)) and len(T)==25 and all(len(x)==6 for x in T))
    for col in zip(*T): require(Counter(col)==Counter({i:5 for i in range(5)}))
    for x,y in combinations(T,2):require(sum(a==b for a,b in zip(x,y))==1)
test('five',affine,json.loads('['+Path('seeds/five.txt').read_text().replace('] [','],[')+']'),
     lambda d:d[1][0].__setitem__(0,4))

def hadamard(H):
    for a,b in combinations(H,2):
        require(sorted((int(x)-int(y))%3 for x,y in zip(a,b))==[0,0,1,1,2,2])
test('ternary',hadamard,'000000 001122 010221 012012 022101 021210'.split(),lambda h:h.__setitem__(1,h[0]))

def cyclic(d):
    k=m//5
    require(len(d)==5 and sorted(x for row in d for x in row[k+1:])==list(range(1,m)))
    for j,row in enumerate(d):
        b=row[0]
        require(b%3==0 if m==21 else b%2==[1,0,1,1,0][j])
        counts=Counter()
        dif=Counter()
        seen=[]
        for mask,r in zip(row[1:k+1],row[k+1:]):
            A=[i for i in range(m) if mask>>i&1]
            require(0<mask<2**m and len(A)==5)
            seen+=A
            counts.update((i-r)%m for i in A)
            dif.update((i-j)%m for i,j in permutations(A,2))
        require(sorted(seen)==list(range(1,m)) and dif==Counter({i:4 for i in range(1,m)}))
        require(counts[b]==2 and counts[(b+19)%m]==0 and len(counts)==m-2)
for m in (21,26):
    test('plane'+str(m),cyclic,rows('plane'+str(m)),lambda d:d[0].__setitem__(1,d[0][2]))

def pair20(d):
    A,T=d['data'],d['T']
    require(len(A)==88 and len(T)==12 and T[0]==d['C'][0]==[0]*5)
    for k in (0,4):
        require(sorted(y//5 for y in d['shifts'][k:k+4])==[0,1,2,3])
        g=A[11*k]
        require(g in range(1,5))
        values=[]
        for i in range(k,k+4):
            require(A[11*i]==g)
            for l in range(11*i+1,11*i+11,2):
                x,j=A[l:l+2]
                values.append((x//5,(x-g*j)%5))
        require(len(set(values))==20)
    for i,j in combinations(range(5),2):
        require(sorted(r[i]^r[j] for r in T)==[x//3 for x in range(12)])
test('pair20',pair20,json.loads(Path('seeds/pair20.json').read_text()),lambda d:d['T'][1].__setitem__(0,2))

def pair25(d):
    A,b,R=d
    require(b==[5,15] and R==[13,9,20,0,19,16,2,11,20,8,17,2,21,1,23,24,7,13,24,3])
    for i in [0,5]:require(sorted(x//5 for x in R[i:i+5])==list(range(5)))
    blocks=[[(x%5,x//5,j) for j,x in enumerate(A[:5])]]
    for i in range(4):
        h,x,*C=A[5+6*i:11+6*i]
        t=1+i//2
        blocks.append([(x%5,x//5,(1-h)*t)]+[
            ((x+(2*h-1)*y)%5,(x//5+(2*h-1)*(y//5))%5,h*t) for y in C])
    require(len({((x-j)%5,y) for B in blocks for x,y,j in B})==25)
    D=Counter(((u-x)%5,(v-y)%5,(k-j)%5) for B in blocks for (x,y,j),(u,v,k) in permutations(B,2))
    for x in range(5):
        for y in range(5):
            require(D[x,y,0]==(2 if x or y else 0))
            for j in range(1,5):
                require(D[x,y,j]+D[-x%5,-y%5,j]==(1 if x or y else 2))
test('pair25',pair25,rows('pair25'),lambda d:d[0].__setitem__(1,1))

def offsets(d):
    S=d['S']
    require(len(set(S))==len(S)==len(d['Z'])==5)
    if 'coef' in d:require(len(d['coef'])==5 and all(c in range(1,5) for c in d['coef']))
    else:
        P=d['perms']
        require(len(P)==5 and all(sorted(a)==sorted(S) and a[0]==P[0][0] for a in P))
        if 'replacement' in d: require(all(a[1]==P[0][1] for a in P))
        else: require('lastshift' in d and all(set(a[1:3])==set(P[0][1:3]) for a in P))

for path in sorted(Path('seeds').glob('T*.json')):
    test(path.stem,offsets,json.loads(path.read_text()),lambda d:d['S'].__setitem__(0,d['S'][1]))
def common(d):
    near=json.loads(Path('nearT48.json').read_text())
    require(near['blocks']==d['blocks'] and sorted(near['S'])==sorted(d['S']))
test('common starter',common,json.loads(Path('seeds/T48.json').read_text()),lambda d:d['blocks'].pop())
