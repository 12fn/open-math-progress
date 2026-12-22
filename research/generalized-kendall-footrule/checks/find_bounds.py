"""Generate rational dual witnesses using a sparse primal simplex tableau."""
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
from pathlib import Path


def solve(s):
    n = len(s)
    edges = [(i,j) for i,j in combinations(range(n),2) if s[i]>s[j]]
    # Maximize sum of edge lengths, subject to a unit budget for total
    # positive divergence. Impose triangle inequalities on decreasing triples.
    a = [{} for _ in s]
    for k,(i,j) in enumerate(edges):
        a[i][k]=1
        a[j][k]=-1
    for i in range(n):
        a[i][len(edges)+i]=-1
    tri = []
    for i,j,k in combinations(range(n),3):
        if s[i]>s[j]>s[k]:
            for x,y,z in [(i,j,k),(i,k,j),(j,k,i)]:
                tri.append((x,y,z))
                a.append({edges.index((x,y)):1,edges.index(tuple(sorted((x,z)))):-1,
                          edges.index(tuple(sorted((y,z)))):-1})
    a.append({len(edges)+i:1 for i in range(n)})
    # Each row is basic variable = rhs - dot(row, nonbasic).
    m=len(edges)+n
    basis=list(range(m,m+len(a)))
    a=[{j:Q(v) for j,v in row.items()} for row in a]
    rhs=[Q(0)]*(len(a)-1)+[Q(1)]
    obj={k:Q(1) for k in range(len(edges))}
    while True:
        ent=min((j for j,v in obj.items() if v>0),default=None)
        if ent is None:
            break
        _,old,r=min((rhs[i]/row[ent],basis[i],i) for i,row in enumerate(a) if row.get(ent,0)>0)
        row=a[r]
        p=row.pop(ent)
        row[old]=1
        row=a[r]={j:v/p for j,v in row.items()}
        rhs[r]/=p
        basis[r]=ent
        for i,b in enumerate(a+[obj]):
            if i==r or ent not in b:
                continue
            v=b.pop(ent)
            if b is not obj:
                rhs[i]-=v*rhs[r]
            for j,u in row.items():
                b[j]=b.get(j,0)-v*u
                if not b[j]:
                    del b[j]
    y=[-obj.get(m+i,0) for i in range(len(a))]
    if y[-1]>Q(9,4):
        raise RuntimeError((s,y[-1]))
    return [[str(q) for q in y[:n]], [[x,y0,z,str(q)] for (x,y0,z),q in zip(tri,y[n:]) if q]]


def long(s):
    t=[]
    for i,x in enumerate(s):
        t.append(1+max((t[j] for j in range(i) if s[j]>x),default=0))
    return max(t)>=5


if __name__=='__main__':
    data={}
    for n in range(5,8):
        for s in permutations(range(n)):
            if long(s):
                data[''.join(map(str,s))]=solve(s)
        print('through',n,len(data),flush=True)
    Path(__file__).with_name('bounds.json').write_text(json.dumps(data,separators=(',',':')).replace(']],"',']],\n"')+'\n')
