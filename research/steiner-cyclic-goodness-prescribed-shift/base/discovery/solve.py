from hunt import row
from collections import Counter
from functools import lru_cache
def spec(r,t):
    n,h=divmod(t,2); f=t%3==2
    if r==9:
        if h and f:
            return t+1,3*t+2,5,[0,n-1,t,2*t]
        if h:J=[n+1]
        elif f:J=[0,n,t,3*n+1,2*t]
        elif t%3==0:J=[n,t]
        else:J=[n+1,t-1]
        return t+1,3*t+2,2,J
    return t+2,3*t+4,2,[0,n+h]+([t] if f else [])+[3*n+h+1]

def leftover(r,t):
    v=18*t+r; k=(5*v+19)//18
    X,Y,M,J=spec(r,t)
    D=set(range(t+1,7*t+r//2+1))
    for j in range(2*t+1):
        if j in J:continue
        x,y,z=row(j,t,X,Y,M)
        assert z>=k
        for i in (x,y,z):D.remove(i)
    return sorted(D)

def covers(v,D,want=1):
    k=(5*v+19)//18
    op=[[] for i in range(3*len(D))]
    for x in D:
        for y in D:
            z=min(x+y,v-x-y)
            if z<max(k,x,y) or z not in D:continue
            for c in range(3):
                a=3*D.index(x)+c;b=3*D.index(y)+(c+x)%3;d=3*D.index(z)+(c if z==x+y else (c+x+y)%3)
                if len({a,b,d})<3:continue
                for i in (a,b,d):
                    op[i].append(((1<<a)|(1<<b)|(1<<d),(x,y,z,c)))
    def rec(pool):
        if not pool:
            yield [];return
        opts=None
        w=pool
        while w:
            i=(w&-w).bit_length()-1;w&=w-1
            choices=[(a,b) for a,b in op[i] if a&pool==a]
            if not choices:return
            if opts is None or len(choices)<len(opts):
                opts=choices
        for a,b in opts:
            for sub in rec(pool^a):yield [b]+sub
    from itertools import islice
    return islice(rec((1<<len(op))-1),want)
def show(r,t):
    D=leftover(r,t)
    L=next(covers(18*t+r,D),None)
    if not L:
        print('fail',r,t);return
    symbols='ABCDEFGHIJKLMNOPQRST'
    def f(d):return symbols[D.index(d)]
    s=' '.join(''.join(map(f,a))+str(c) for *a,c in sorted(L))
    print(r,t%6,s, D)
    return s
if __name__=='__main__':
 for r in (9,15):
    for t in range(600,606):
        show(r,t)
        show(r,2+(t-2)%6)
