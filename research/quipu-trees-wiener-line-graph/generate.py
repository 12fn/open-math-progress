"""Produce examples. No imports from the independent checkers."""
from pathlib import Path
from math import isqrt, comb
from itertools import product

OUT = Path(__file__).with_name('certificates')

def four(n):
    sums = {}
    for a in range(isqrt(n)+1):
        for b in range(isqrt(n-a*a)+1):
            v = a*a+b*b
            sums[v] = (a,b)
            if n-v in sums:
                return sums[n-v] + (a,b)
    raise ArithmeticError

def weights(r):
    tr = [sum(x*abs(i-j) for j,x in enumerate(r)) for i in range(len(r))]
    return tr, sum(tr) + sum(x*y for x,y in zip(tr,r))//2 + sum(r)*(sum(r)-1)

def quipu(D):
    k = D-2
    m = comb(k,2)+1
    t = m-k
    a = t+2
    r = [0,1,1,comb(k+1,2)] + [1]*(t-2) + [0]
    w,c = weights(r)
    R = sum(r)
    linear = 2*(sum(w[1:-1])+(k-1)*w[3])+R*m-4*a*m
    # Use a small representative depending on H to make the tests inexpensive.
    for H in range(max(3,linear//m),linear//m+2*R+100):
        half = c-a*a + H*(linear-m*H)//2
        x = (m*half)%R
        if 2*x>R:
            x -= R
        K,rem = divmod(-half-(R-2)*x-R*x*x,R)
        if rem == 0 and 0 <= K < H*H and abs(x)<H:
            hub = [H+d for y in four(K) for d in (y,-y)] + [H]*(k-8)
            return [[1,H+x],[H-x],hub]+[[H] for _ in range(t-2-1)]+[[H,1]]
    raise ArithmeticError

def index(rows):
    # Sum depths and within-group distances directly for path groups.
    W = count = left = 0
    for row in rows:
        left += count
        span = 0
        W += left
        count += 1
        for l in row:
            S = comb(l+1,2)
            W += comb(l+1,3) + l*(left+span) + count*S
            count += l
            span += S
        left += span
    return count,W

def small(groups):
    sites = [i for i,g in enumerate(groups) for _ in range(g)]
    r = [comb(g+(i>0)+(i+1<len(groups))-1,2) for i,g in enumerate(groups)]
    tr,c = weights(r)
    R = sum(r)
    def defect(l):
        return c+sum(x*tr[i]+R*comb(x+1,2) for x,i in zip(l,sites))-(len(groups)-1+sum(l))**2
    d = len(sites)-1
    A,B,C = R-2,-2*d,d*(R-2*d)
    D = B*B-A*C
    for tail in product(range(1,12),repeat=d):
        for head in range(13,121):
            l = (head,)+tail
            if defect(l): continue
            F = 2*defect([head+1,*tail])-A
            G = 2*defect([head]+[x+1 for x in tail])-C
            U,V = F,B*F-A*G
            if min(U,V)<=0: continue
            q = 1
            while isqrt(D*q*q+1)**2 != D*q*q+1:
                q += 1
            rows = [[x for x,j in zip(l,sites) if j==i] for i in range(len(groups))]
            return rows,[A,B,C,F,G,D,U,V,isqrt(D*q*q+1),q]
    raise ArithmeticError

def emit(name,rows,data=()):
    N,W = index(rows)
    degrees = [len(g)+(i>0)+(i+1<len(rows)) for i,g in enumerate(rows)]
    M = sum(comb(d,2) for d in degrees)+sum(x-1 for g in rows for x in g)
    lines = [[len(rows),max(degrees),N,M,W], *[[len(g),*g] for g in rows], [len(data),*data]]
    text = ''.join(' '.join(map(str,line))+'\n' for line in lines)
    (OUT/(name+'.txt')).write_text(text)
    print(name,*lines[0],*data)

if __name__ == '__main__':
    for D in (10,11,12):
        emit('degree'+str(D),quipu(D))
    for i,g in enumerate(([4],[5],[2,3],[2,1,2]),1):
        emit('seed'+str(i),*small(g))
