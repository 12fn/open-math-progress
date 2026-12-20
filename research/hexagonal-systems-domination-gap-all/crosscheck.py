"""Independent lattice growth and graph optimization, without the profile tables."""
from base.discovery.small import canonical, grow, minimize
from base.check_witness import DIR, graph, require
from collections import Counter
from functools import lru_cache
from pathlib import Path

def decode(word):
    letters=iter(word)
    centers=[]
    delta={'E':(), 'S':(0,), 'A':(1,), 'R':(-1,), 'F':(1,-1)}
    def walk(x,y,d):
        centers.append((x,y))
        for step in delta[next(letters)]:
            e=(d+step)%6
            a,b=DIR[e]
            walk(x+a,y+b,e)
    walk(0,0,0)
    require(len(set(centers))==len(word)==len(centers),'bad word')
    return canonical(centers)

@lru_cache(None)
def classify(shape):
    adj,contacts=graph(shape)
    n=len(shape)
    require(len(contacts)==n-1,'extra contact')
    deg=Counter(j for e in contacts for j in e)
    chosen=[]
    for mode in [False,True]:
        sol=set(minimize(adj,mode))
        require(all(v in sol or sol&ns for v,ns in enumerate(adj)),'uncovered vertex')
        require(not mode or all(sol.isdisjoint(adj[v]) for v in sol),'adjacent choices')
        chosen.append(len(sol))
    return (n,sum(d==3 for d in deg.values()),*chosen)

def crosscheck(text,limit=10):
    records,strict=text.split('# all words of gap two, one per orbit\n')
    bins={}
    for row in records.splitlines()[3:]:
        n,b,g,i,k,w=row.split()
        key=tuple(map(int,(n,b,g,i)))
        require(key not in bins and classify(decode(w))==key,'incorrect sample')
        bins[key]=int(k)
    words=strict.split()
    systems={decode(w) for w in words}
    require(len(systems)==len(words)==21,'gap two orbit count')
    require(Counter(map(classify,systems))=={a:k for a,k in bins.items() if a[3]-a[2]==2},
            'gap two solutions')
    print('Verified every bin sample and all 21 distinct gap-two systems by graph elimination.',
          flush=True)
    pool={((0,0),)}
    for n in range(1,limit+1):
        expected={key:k for key,k in bins.items() if key[0]==n}
        require(Counter(map(classify,pool))==expected,'independent census at size '+str(n))
        print('Graph cross-check',n,len(pool),flush=True)
        if n<limit:
            pool=grow(pool)

if __name__=='__main__':
    crosscheck(Path('census.txt').read_text())
