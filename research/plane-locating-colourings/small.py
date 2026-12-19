"""Verify the small counting tables and exhaust the Fano exception. Standard library."""
from itertools import combinations_with_replacement as profiles
from pathlib import Path
import json,sys

def fano():
    # Points and line normals are nonzero binary triples. Graph distances from BFS.
    g=[set() for _ in range(14)]
    for a in range(1,8):
        for b in range(1,8):
            if (a&b).bit_count()%2==0:
                g[a-1].add(b+6)
                g[b+6].add(a-1)
    dist=[]
    for v in range(14):
        d=[15]*14
        d[v]=0
        queue=[v]
        for a in queue:
            for b in g[a]:
                if d[b]==15:
                    d[b]=d[a]+1
                    queue.append(b)
        dist.append(d)
    # Interleaving the parts prunes improper colourings earlier.
    order=[z for i in range(7) for z in (i,i+7)]
    colour=[-1]*14
    def rec(t,used):
        if t==14:
            seen=set()
            for v in range(14):
                code=[15]*4
                for j,c in enumerate(colour):
                    if dist[v][j]<code[c]:
                        code[c]=dist[v][j]
                seen.add(tuple(code))
                if len(seen)<=v:
                    return 0
            return 1
        a=order[t]
        banned={colour[b] for b in g[a]}
        count=0
        for c in range(min(used+1,4)):
            if c not in banned:
                colour[a]=c
                count+=rec(t+1,max(used,c+1))
        colour[a]=-1
        return count
    return rec(0,0)

def capacity(k):
    # mixed-only bound from two disjoint intersecting families.
    return 3*k*2**(k-4)

def weights(t):
    return sorted((a.bit_count() for a in range(1,1<<t)),reverse=True)

def table(q,k):
    n=q*q+q+1
    cap=2**(k-2)
    f=[0]
    for x in range(1,cap+1):
        # Evaluate all quadratic incidence inequalities.
        f.append(max(-((x*(x-1)-2*j*(q+1)*x)//(j*(j+1))) for j in range(1,q+2)))
    if q==7:
        for x in range(1,17):
            e=int(x>=9)
            if f[x]+22*e<4*x+4 or 2*f[x]<3*x+13+31*e:
                raise ValueError('linear bound')
    options=[(sum(f[x] for x in a),list(a))
             for a in profiles(range(1,cap+1),k) if sum(a)==n]
    low=min(options)[0]
    chosen=[a for w,a in options if w==low]
    top=sorted(k*weights(k-1),reverse=True)[:2*n]
    high=sum(top)
    if 2*low < high: raise ValueError('no mixed contradiction')
    # Equality forces all selected signatures to have weight >= min(top).
    if 2*low==high:
        limit=sum(v>=min(top) for v in weights(k-1))
        for a in chosen:
            for b in chosen:
                if max(x+y for x,y in zip(a,reversed(b)))<=limit:
                    raise ValueError('no contradiction at equality')
    result=dict(k=k,mixed_min=low,minimizers=chosen,total_max=high)
    if q==4:
        def gap(x,t):return f[x]-sum(weights(t)[:x])
        left=min(gap(21-sum(a),4)+sum(gap(x,3) for x in a)
                 for a in profiles(range(1,5),4) if 1<=21-sum(a)<=8)
        right=min(sum(gap(x,4) for x in b)
                  for b in profiles(range(1,9),4) if sum(b)==21)
        if left+right<=0: raise ValueError('no pure contradiction')
        result.update(pure_gap=[left,right])
    return result

def check(path):
    data=json.loads(Path(path).read_text())
    targets={2:4,3:4,4:5,5:5,7:6,8:6,9:6,13:7}
    if set(data)!=set(map(str,targets)):raise ValueError('orders')
    for q,k in targets.items():
        n=q*q+q+1
        if q==2:
            sol=fano()
            if sol: raise ValueError('counterexample')
            expected=dict(k=k,solutions=0)
        else:
            for a in range(1,k):
                if (k+a)*2**(k-a)>=4*n and (q,a)!=(4,1):
                    raise ValueError('pure palette')
            if q==4 and 8+3*4>=n: raise ValueError('two pure colours')
            if q in (4,7):expected=table(q,k)
            else:
                if capacity(k)>=n: raise ValueError('capacity')
                expected=dict(k=k,capacity=capacity(k))
        if data[str(q)]!=expected:raise ValueError(f'table mismatch at {q}')
        print(f'q={q}  lower={k+1} OK')
if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else 'certificates/small.json')
