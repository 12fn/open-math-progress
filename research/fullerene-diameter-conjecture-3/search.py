"""Certificate producer. Follow three honeycomb directions from each centre
of a unit triangle, changing oriented frames across icosahedron sides."""
from collections import deque
import json
from pathlib import Path

def frames():
    upper=lambda k: 1 + k%5
    lower=lambda k: 6 + k%5
    a=[]
    for k in range(5):
        x,y,z,w=upper(k),upper(k+1),lower(k),lower(k+1)
        a.extend([(0,x,y),(y,x,z),(y,z,w),(11,w,z)])
    return a

def rot(t,k):
    return t[k:] + t[:k]

def board(i,j):
    scale=3*(i*i+i*j+j*j)
    def change(x,y):
        b=(i+j)*x + j*y
        c=i*y - j*x
        return (scale-b-c,b,c)
    def owned(t):
        return min(t)>0 or (min(t)==0 and t[(t.index(0)+1)%3]>t[(t.index(0)+2)%3])
    tiles={}
    for x in range(-3*j,3*i+1):
        for y in range(3*(i+j)+1):
            if x%3!=0 and (x-y)%3==0:
                t=change(x,y)
                if owned(t):
                    s=1 if x%3==1 else -1
                    tiles[t]=[change(x+s*dx,y+s*dy) for dx,dy in [(1,1),(1,-2),(-2,1)]]
    faces=frames()
    def step(f,t):
        if owned(t):
            return f,t
        a=t.index(min(t))
        _,v,w=rot(faces[f],a)
        g,b=next((g,b) for g,T in enumerate(faces) for b in range(3)
                 if rot(T,b)[1:]==(w,v))
        p,q,r=rot(t,a)
        return g,rot((-p,scale-q,scale-r),-b)
    keys=[(f,t) for f in range(20) for t in sorted(tiles)]
    ids={e:n for n,e in enumerate(keys)}
    adj=[[ids[step(f,u)] for u in tiles[t]] for f,t in keys]
    return keys,adj

def bfs(adj,s):
    todo=deque([s])
    d=[-1]*len(adj)
    d[s]=0
    while todo:
        a=todo.popleft()
        for b in adj[a]:
            if d[b]<0:
                todo.append(b)
                d[b]=d[a]+1
    return d

def probe(i,j,save=False):
    keys,adj=board(i,j)
    reps=[a for a,(f,t) in enumerate(keys) if f==0 and t==min(t,rot(t,1),rot(t,2))]
    labels=[(s,bytes(bfs(adj,s))) for s in reps]
    D=max(max(d) for _,d in labels)
    print((i,j),len(keys),D,flush=True)
    if save:
        import zlib
        d={'ij':[i,j],'diameter':D,'rows':[(s,row.hex()) for s,row in labels]}
        Path(f'cert/{i}-{j}.json.z').write_bytes(zlib.compress(json.dumps(d).encode(), 6))
    return D

if __name__=='__main__':
    Path('cert').mkdir(exist_ok=True)
    for i in range(1,6):
        for j in range(i,max(9,3*i+2)):
            probe(i,j,save=True)
    probe(2,10,save=True)
