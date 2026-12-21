"""Optional discovery of the enlarged orbits and signed coordinate maps."""
from itertools import permutations, combinations

def bit(x,i):
    return (x>>i)&1

def even(x):
    return x | ((x.bit_count()%2)<<4)
E = list(map(even,range(16)))

def action(p):
    return [sum(bit(x,j)<<i for i,j in enumerate(p[:4])) for x in E]

def image(N,l):
    return sum(bit(N,x)<<i for i,x in enumerate(l))
signs = [sum((((x&k).bit_count()^c)&1)<<x for x in range(16)) for c in range(2) for k in range(16)]

def orbit(N,n=4):
    o=set()
    for p in permutations(range(n)):
        t=action(p)
        for a in range(16):
            m=image(N,[x^a for x in t])
            o.update(m^s for s in signs)
    return o

def ww():
    labels={}
    sizes={}
    for N in range(65536):
        if N not in labels:
            o=orbit(N)
            assert N==min(o) and labels.keys().isdisjoint(o)
            labels.update(dict.fromkeys(o,N))
            sizes[N]=len(o)
    return labels,sizes

def swap(i,j):
    p=list(range(5));p[i],p[j]=p[j],p[i]
    return action(p)

def classes():
    labels,sizes=ww()
    out={}
    for N in sizes:
        a=frozenset(labels[image(N,swap(i,4))] for i in range(5))
        out.setdefault(a,[]).append(N)
    assert all(set(L)==a for a,L in out.items())
    return list(out.values())
swaps={(i,j):swap(i,j) for i,j in combinations(range(5),2)}

def blocks(N):
    parts=list(range(5))
    for (i,j),l in swaps.items():
        if image(N,l)==N: parts[j]=parts[i]
    return sorted([tuple(i for i in range(5) if parts[i]==j) for j in set(parts)],key=lambda b:-len(b))

def best(N):
    def key(m):
        b=blocks(m)
        return len(b),-len(b[0]),m.bit_count(),m
    return min((image(N,[x^a for x in range(16)])^s for a in range(16) for s in signs),key=key)

if __name__=='__main__':
    for L in classes():
        m=best(L[0])
        print(L,m,blocks(m),[format(x,'05b')[::-1] for i,x in enumerate(E) if bit(m,i)])

def transport(source,target):
    """Find t_target(x) = (-1)^(c + k.x) t_source(p(x) xor a)."""
    for p in permutations(range(5)):
        y = [even(i) for i in action(p)]
        for a in E:
            L=[((bit(target,x%16)+bit(source,(z^a)%16)+
                 x.bit_count()//2+(z^a).bit_count()//2)&1)
                for x,z in zip(E,y)]
            k=sum((L[1<<i]^L[0])<<i for i in range(4))
            if all(t==((L[0]+(k&x).bit_count())&1) for x,t in enumerate(L)):
                return ''.join(map(str,p)),a,k,L[0]
    raise ValueError((source,target))
