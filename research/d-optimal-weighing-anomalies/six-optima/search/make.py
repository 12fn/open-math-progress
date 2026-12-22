# Build the numerical certificate independently from the generated edge lists.
import json
from collections import Counter
from math import comb

def inspect(a):
    n=len(a)
    colors=[None]*n
    colors[0]=1
    queue=[0]
    for i in queue:
        for j in a[i]:
            if not colors[j]:
                colors[j]=-colors[i]
                queue.append(j)
            elif colors[i]==colors[j]:
                return None
    # Power sums for the Gram matrix on one side
    points=[i for i,c in enumerate(colors) if c==1]
    gram=[[len(a[i]&a[j]) for i in points] for j in points]
    powers=gram
    tr=[]
    for k in points:
        tr.append(sum(row[i] for i,row in enumerate(powers)))
        powers=[[sum(u*v for u,v in zip(x,y)) for x in gram] for y in powers]
    c=[1]
    for i in range(1,len(tr)+1):
        x=-sum(r*s for r,s in zip(c[::-1],tr))
        assert x%i==0
        c.append(x//i)
    q=[1]
    for x in c[1:-1]:
        q.append(9*q[-1]+x)
    assert c[-1]==-9*q[-1]
    return [2*x for x in tr],q

def prod(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out

def design(p,q,offset):
    # q descending, output P ascending
    d=p-3
    f=[0]
    for x in q:
        f=prod(f,[d*d,2*d*p,p*p])
        f[0]+=x
    while not f[-1]:f.pop()
    if offset==10:
        f=prod([2*d,p],f)
        return prod([4*p*p,4*p*p],prod(f,f))
    return prod([8*p*d,4*p*p],f)

graphs={v:[] for v in range(34,41,2)}
for line in open('cert/graphs'):
    n,*e=map(int,line.split())
    a=[set() for _ in range(n)]
    for i,j in zip(e[::2],e[1::2]):
        a[i].add(j)
        a[j].add(i)
    graphs[n].append(a)
data={}
for n,items in graphs.items():
    order=sorted((r,i) for i,a in enumerate(items,1) if (r:=inspect(a)))
    (tr,q),best=order[0]
    hist=sorted(Counter(t[3] for (t,_),i in order).items())
    print(n,len(items),len(order),best,hist)
    print('Q',q)
    d={'graph':best,'Q':q,'even':tr,'histogram':hist,'first':design(n//2,q,10)}
    if n%4==0:d['second']=design(n//4,q,11)
    data[str(n)]=d
with open('cert/results.json','w') as f:
    json.dump(data,f,indent=2)
    f.write('\n')
