"""Discovery only. Compressed prefixes followed by modular rational reconstruction."""
from itertools import combinations
import json

def terms(L):
    R = range(9)
    dist = [[abs(x%3-y%3)+abs(x//3-y//3) for y in R] for x in R]
    alphabet = []
    for k in range(10):
        for A in combinations(R,k):
            if all(dist[x][y]>L for x,y in combinations(A,2)):
                alphabet.append((A,tuple(min([L+1]+[row[x] for x in A]) for row in dist)))
    # closest previous distance at the cut and age of oldest uncovered vertex
    initial = ((L+1,)*9, (-1,)*9)
    ids = {initial:0}
    queue = [initial]
    edges = []
    ends = []
    for i,(near,age) in enumerate(queue):
        if max(age)<0:
            ends.append(i)
        out = []
        for A,d in alphabet:
            if any(near[x]<L for x in A):
                continue
            v = tuple(min(a+1,b) for a,b in zip(near,d))
            w = tuple(t+1 if t>=0 and t+1+b>L else (0 if a>L else -1)
                      for t,b,a in zip(age,d,v))
            if max(w)>=L:
                continue
            if (v,w) not in ids:
                ids[v,w] = len(queue)
                queue.append((v,w))
            out.append(ids[v,w])
        edges.append(out)
    vec = [0]*len(queue)
    vec[0] = 1
    while True:
        new = [0]*len(queue)
        for x,targets in zip(vec,edges):
            for j in targets:
                new[j]+=x
        vec = new
        yield sum(new[j] for j in ends)

def fit(a,p=1000000007):
    # Euclidean algorithm on x^N, truncated series; track multiplier.
    def trim(t):
        while t and not t[-1]:
            t.pop()
        return t
    def sub(f,g,k,c):
        t = f + [0]*max(0,k+len(g)-len(f))
        for j,b in enumerate(g):
            t[j+k] = (t[j+k]-b*c)%p
        return trim(t)
    r,s = [0]*len(a)+[1],[x%p for x in a]
    u,v = [],[1]
    while len(s)>len(a)//2:
        k = len(r)-len(s)
        c = r[-1]*pow(s[-1],-1,p)%p
        r,u = sub(r,s,k,c),sub(u,v,k,c)
        if len(r)<len(s):
            r,s,u,v = s,r,v,u
    q = [(x*pow(v[0],-1,p)+p//2)%p-p//2 for x in v]
    num = trim([sum(q[j]*a[n-j] for j in range(min(n+1,len(q)))) for n in range(len(a))])
    return dict(P=num,Q=q)

if __name__=='__main__':
    data = []
    for L in range(1,7):
        it = terms(L)
        entry = fit([0]+[next(it) for _ in range(239)])
        data.append(entry)
        print(L,*(len(t)-1 for t in entry.values()))
    with open('cert/small.json','w') as f:
        f.write('[\n'+',\n'.join(json.dumps(row) for row in data)+'\n]\n')
