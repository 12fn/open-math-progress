def sizes(b,m):
    t=(m-6)//2
    count=(b+5)//2
    return [2*(((i+1)*count+t//2)//t-(i*count+t//2)//t) for i in range(t)]
def required(b,m):
    P=b+m
    yield b,P
    dlist=sizes(b,m)
    done=0
    for j in range(1,m-5):
        d=0 if j%2 else dlist[j//2-1]
        yield b-d,abs(2*(j+done)-P+d)
        done+=d
if __name__=='__main__':
    S={}
    weird=[]
    for b in range(9,31,2):
        for m in range(2*((4*b+1)//6),4*b,2):
            for h,y in required(b,m):
                S[h]=max(S.get(h,0),y)
                if h*h<y or h==3 and y!=1:weird.append((b,m,h,y))
    print(S,weird[:20])
    for m in range(12,22,2): print(m,sizes(9,m),list(required(9,m)))

def short(h,y,r):
    D=(y-1)//2
    if h==3 or not D or r==1:return False
    if h==5:return r%D>r//D
    return (h-5)*r<D

def needed():
    return sorted({(h,y,r) for b in range(9,31,2) for m in range(2*((4*b+1)//6),4*b,2)
                   for h,y in required(b,m) for r in range(1,57) if short(h,y,r)})

from pathlib import Path
from functools import lru_cache
import json
from ranks import magic

@lru_cache(None)
def tables(name):
    with open(Path(__file__).with_name("lab")/(name+".jsonl")) as src:
        return {tuple(z[:-1]):z[-1] for z in map(json.loads,src)}

def five(n,d):
    if n<(2-n%2)*d:
        return [x.copy() for x in tables("tunes")[n,d]]
    N=2*n
    t=0
    A=[[] for _ in range(5)]
    for l in ([n] if n%2 else [d,n-d]):
        u=(l-d)//2
        for i,j,k in magic(l):
            low=[2*t+u+i,l-1-i,i,j,k]
            high=[2*N-1-2*t-i-l*(i>=u),l-1-j,l-1-k,i,(u-1-i)%l]
            for row,base in [(low,[0,N-t-l,N-t-l,t,N-t-l]),(high,[0,t,t,N-t-l,t])]:
                for arr,x,y in zip(A,row,base):arr.append(x+y)
        t+=l
    return A

def smallgroup(a,b,X,marked):
    from even import group
    r=a//2
    d=len(marked);h=b-d
    y=abs(X+d)
    if r==1 and d<=4:return group(a,b,X,marked)
    if short(h,y,r):
        ranks=tables('groups')[h,y,r]
        L=[ranks[i*h:i*h+h] for i in range(a)]
    else:
        D=(y-1)//2
        assert y%2
        # Choose r disjoint pairs in the lower flank with gaps D or D+1.
        w=r*(h-3)
        pairs=[]
        if D and h==5:
            offset=0
            for i in range(r//D):
                jump=D+(i<r%D)
                for j in range(jump):
                    pairs.append((offset+j,offset+j+jump))
                offset+=2*jump
        elif D:
            available=set(range(w))
            starts=(x for x in range(w) if x in available and x+D in available)
            for i in range(r):
                x=next(starts)
                pairs.append((x,x+D))
                available.difference_update([x,x+D])
        L=[[] for i in range(a)]
        for i,p in enumerate(magic(a)):
            flip=bool(D and pairs[i%r][1]-pairs[i%r][0]!=D)
            L[2*(i%r)+((i>=r)^flip)]=[w+j*a+x for j,x in enumerate(p)]
        free=set(range(w))
        for i,(x,y0) in enumerate(pairs):
            L[2*i].extend([y0,a*h-1-x])
            L[2*i+1].extend([x,a*h-1-y0])
            free.difference_update([x,y0])
        for R in L:
            while len(R)<h:
                x=free.pop()
                R.extend([x,a*h-1-x])
    out=[]
    for i in range(a):
        A=[]
        for j in range(d//2):
            x=i//2*d+2*j
            A.extend([x+i%2,a*b-2-x+i%2])
        R=[x+r*d for x in L[i^(X+d<0)]]
        row=[(A if j in marked else R).pop() for j in range(b)]
        assert 2*sum(row)-b*(a*b-1)==X*(-1)**i
        out+=row
    return out
