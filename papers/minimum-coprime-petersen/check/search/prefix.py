"""Search for a starting piece (cycle=False) or a complete labeling (cycle=True) with r columns and stride s.
The even labels are placed at fixed positions, the odd ones greedily with exchanges."""
from random import Random
from math import gcd,prod
def graph(r,s,cycle):
    # vertices 2i=v_i, 2i+1=u_i
    edges=[]
    boundary=set()
    for i in range(r):
        edges.append((2*i,2*i+1))
        for t,d in enumerate([1,s]):
            x=2*i+t
            y=2*((i+d)%r)+t
            if i+d<r or cycle: edges.append((x,y))
            else:boundary.update([x,y])
    return edges,boundary
def positions(r,s):
    # even label slots
    return [2*i+(i+r)%2 for i in range(r) if not (r%2 and i<s and i%2==0)]
def cutoff(r,s):
    return 2*r+s*(r%2)
def prefix(r,s,cycle):
    g,B=graph(r,s,cycle)
    ran=Random(10000*s+2*r+cycle)
    E=positions(r,s)
    O=sorted(set(range(2*r))-set(E))
    EO={x:[] for x in O}
    OO={x:[] for x in O}
    for a,b in g:
        if a not in EO:a,b=b,a
        if b in EO:OO[a].append(b);OO[b].append(a)
        else:EO[a].append(b)
    C=cutoff(r,s)
    smooth=lambda a:210**10%a==0
    P=list(range(2,C+1,2))
    U=sorted(O,key=lambda i:(i not in B,not OO[i]))
    for step in range(80):
        ran.shuffle(P)
        if step%4!=3:P.sort(key=lambda a:(a%3==0,a%5==0))
        if B:P.sort(key=lambda a:not smooth(a))
        x=dict(zip(sorted(E,key=lambda v:v not in B),P))
        L=list(range(1,C+1,2))
        ran.shuffle(L)
        if step%4!=3:L.sort(key=lambda a:(a%3!=0,a%5!=0))
        if B:L.sort(key=lambda a:not smooth(a))
        def legal(i,a):
            return (i not in B or smooth(a)) and all(gcd(a,x.get(j,1))==1 for j in EO[i]+OO[i])
        for t,i in enumerate(U):
            for j in range(t,len(L)):
                if legal(i,L[j]):
                    L[t],L[j]=L[j],L[t]
                    x[i]=L[t]
                    break
            else:
                for k in U[:t]:
                    if k not in B and not OO[k] and legal(i,x[k]) and legal(k,L[t]):
                        x[i],x[k]=x[k],L[t]
                        break
                else: break
        else:
            if all(gcd(x[a],x[b])==1 for a,b in g):
                return [x[i] for i in range(2*r)]
