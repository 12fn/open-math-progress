"""Independent raw certificate checker. No imports from the generator or expander."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from check import ROWS, check

def require(ok,detail):
    if not ok:
        raise ValueError(detail)

def read(path):
    return [tuple(map(int,row.split())) for row in path.read_text(encoding='ascii').splitlines()]

def orbit(v,s,records):
    """Check one layer by tracking actual pairs through an explicit permutation."""
    g,w,t=records[0]
    n=v-w
    m=s-t
    require(1<=g and 0<=w<v and 0<=t<s and n%g==m%g==0,'bad parameters')
    require((w==t==0) or (w%2==t%2==1),'bad hole')
    require((len(records)-1)*g+t*(w-1)//4==s*(v-1)//4,'bad orbit count')
    perm=list(range(v+s))
    for start,end in [(0,n),(v,v+m)]:
        for x in range(start,end,g):
            perm[x:x+g]=list(range(x+1,x+g))+[x]
    used=set()
    for a,b,i,j in records[1:]:
        require(0<=a<v and 0<=b<v and 0<=i<s and 0<=j<s and a!=b and i!=j,'bad base')
        support=[a,b,v+i,v+j]
        require(sum(perm[x]==x for x in support)<=1 or g==1,'two fixed points')
        require(sum([a>=n,b>=n,i>=m,j>=m])<=1,'two hole points')
        for _ in range(g):
            for p in combinations(sorted(support),2):
                require(p not in used,'pair collision')
                used.add(p)
            support=[perm[x] for x in support]
    return g,w,t

def frame(n,a,records):
    """Verify ALL the paper's input SFS properties in unordered support form."""
    labels=[b for b in range(n) for _ in range(4 if b<a else 2)]
    v=2*n
    s=len(labels)
    seen=set()
    for x,y,i,j in records:
        require(0<=x<v and 0<=y<v and 0<=i<s and 0<=j<s,'frame bounds')
        require(x//2!=y//2 and labels[i]!=labels[j],'frame diagonal')
        for p in combinations(sorted([x,y,v+i,v+j]),2):
            require(p not in seen,'frame collision')
            seen.add(p)
    for i,l in enumerate(labels):
        for x in range(v):
            require(((x,v+i) in seen)==(x//2!=l),'wrong frame coverage')

def main():
    pars={}
    for p in sorted(Path('bases').iterdir()):
        v,s=map(int,p.name.split('-'))
        pars[v,s]=orbit(v,s,read(p))
    for g,w,t in pars.values():
        require(t*(w-1)<4 or (w,t) in pars, 'missing subcode')
    target={(v,s) for v in list(range(3,80,2))+[165,175,191]
            for s in range(v,2*v,2) if (v,s)!=(5,7)}
    require(set(pars)==target,'incomplete or unexpected base set')
    print('all',len(target)-267,'ordinary base cases through v=79 verified')
    for residue in [1,3]:
        shape=Counter()
        for (v,s),(g,w,t) in pars.items():
            if v>=23 and v%4==residue:
                require(g>=v//10 and 2*w<=v,"conjecture bound")
                shape[(v-w)//g,(s-t)//g]+=1
        print("v mod 4 =",residue,"number",sum(shape.values()),"layer pairs",sorted(shape.items()))
    for v in ROWS:
        data=[pars[v,s] for s in range(v,2*v,2)]
        periods=[g for g,w,t in data]
        require(min(periods)>1,'trivial top group')
        print(v,len(data),'periods',sorted(Counter(periods).items()),
              'moving layers V',sorted(set((v-w)//g for g,w,t in data)))
    for n in range(5,11):
        for a in range(n+1):
            frame(n,a,read(Path(f'frames/{n}-{a}')))
    print('verified',len(pars),'cyclic files and 51 frame files')
    check(5,7,Path('five-seven.txt').read_text().splitlines())
    # A size-seven solution would give a 2-factor on seven disjointness vertices.
    # Delete impossible graphs even without assuming anything about degrees in V.
    for G in combinations(list(combinations(range(5),2)),7):
        nbr={e:[f for f in G if set(e).isdisjoint(f)] for e in G}
        if min(map(len,nbr.values()))<2: continue
        forced=Counter(f for x in nbr.values() if len(x)==2 for f in x)
        require(max(forced.values(),default=0)>2,'2-factor not ruled out')
    print('verified exceptional value 6')
if __name__=='__main__':
    main()
