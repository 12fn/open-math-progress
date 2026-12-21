import sys
from hunt import row
from collections import Counter
from itertools import permutations

def parse(s):
    params,J,L=[list(map(int,x.split())) for x in s.split(':')]
    r,h,D,d2,U,A,B,M,rad=params
    t=1200+h;v=18*t+r;k=(5*v+19)//18
    u=t+U;X=t+1+A;Y=k-X-u+B
    R=list(zip(*[iter(L)]*3))
    skip={}
    for j,c in zip(*[iter(J)]*2):
        skip[j]=row(j,u,X,Y,M)
        R.extend([skip[j]]*(3-c))
    return params,skip,R
def colors(R,rem,p=600):
    def mod(x):
        a=(x+p//2)//p
        return (x+a*rem)%3
    tot=Counter(i for a in R for i in a)
    assert all(t%3==0 for t in tot.values())
    pool=Counter({(i,c):t//3 for i,t in tot.items() for c in range(3)})
    choices={}
    for x,y,z in R:
        op={}
        for b in range(2):
            a,d=(y,x) if b else (x,y)
            for c in range(3):
                opt=((a,c),(d,(c+mod(a))%3),(z,c if x+y==z else (c+mod(a+d))%3))
                if all(pool[i]>=v for i,v in Counter(opt).items()):op[2*c+b]=opt
        choices[x,y,z]=op
    def rec(S):
        if not S:return {}
        best=10
        for i in sorted(S):
            op=[b for b,a in choices[R[i]].items() if all(pool[x] for x in a)]
            if len(op)<best:
                best=len(op);opts=op;j=i
                if best==0:return
        if len(S)==len(R):opts=[b for b in opts if b<2]
        for b in opts:
            a=choices[R[j]][b]
            pool.subtract(a)
            W=rec(S-{j}) if all(pool[x]>=0 for x in a) else None
            pool.update(a)
            if W is not None:
                W[j]=b;return W
    sol=rec(set(range(len(R))))
    if sol is not None:return ''.join(str(sol[i]) for i in range(len(R)))
def step(data):
    _,skip,R=data
    return 600 if all(abs((x+300)%600-300)<100 for x in [*skip]+[i for a in R for i in a]) else 300
if __name__=='__main__':
 for f in sys.argv[1:]:
    best={}
    for ln in sorted(open(f),key=lambda s:(-step(parse(s)),len(parse(s)[2]),len(s))):
        params,skip,R=parse(ln)
        p=step((params,skip,R))
        needed=set(range(3))-set(best)
        if not needed:break
        if p<600 and params[1]<2 and not f.startswith('try'):continue
        for rem in sorted(needed):
            sol=colors(R,rem,p)
            if sol:
                print(f,rem,p,len(R),sol,ln.strip(),flush=True)
                best[rem]=sol
    print(f,sorted(best))
