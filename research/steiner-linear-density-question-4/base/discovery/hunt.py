"""Find repairs of middle intervals. Pack n*A+B with n a large multiple of 3."""
from collections import Counter,defaultdict
from itertools import product,combinations_with_replacement
P=300
def row(j,u,X,Y,mode):
    l=(j+u+mode%2)%(2*u+1)
    m=3*u-l-j
    a,b=((j,l),(j,m),(m,l))[mode//2]
    x,y=X+a,Y+b
    return x,y,x+y

def get(r,t,opt=0):
    v=18*t+r; k=(5*v+19)//18
    m=3 if r%3==0 else 1
    # fixed HHL, returns LLH pool
    if r==1:
        n=7*t+opt+2
        lo=t+1
        D=Counter(range(lo,7*t+1))
        D[7*t+2+opt]+=1
        D[6*t+2+opt]-=1
        # omitted t-1 from endpoints, need extra endpoint pair t
        hh=[(t-1,6*t+2+opt,7*t+1+opt)]
    elif r==13:
        n=7*t+8
        lo=t+2
        D=Counter(range(lo,n+1))
        z=7*t+4+opt
        w=14*t+13-z
        hh=[(t,z-t,z),(t+1,w-t-1,w)]
        for a in hh:D.subtract(a[1:])
    else:
        n=7*t+r//2
        lo=t+1
        D=Counter({x:3 for x in range(lo,n+1)})
        S=(21*t+12)//2 if r==9 else 12*t+12
        assert r!=9 or t%2==0
        y=S//2+opt
        hh=[(lo,i,i+lo) for i in [y,S-y]]
        for a in hh:D.subtract(a)
    if min(D.values())<0:return
    assert sum(x*w*(1 if x<k else -1) for x,w in D.items())==0
    return D,k,hh,m,lo
def build(t,F,config,rad):
    D,k,hh,m,lo=F
    U,A,B,mode=config
    u=t+U;X=lo+A;Y=k-X-u+B
    rem=D.copy()
    pool=Counter()
    core={}
    for j in range(2*u+1):
        x,y,z=row(j,u,X,Y,mode)
        c=0
        if x<y<k<=z:
            c=min(rem[x],rem[y],rem[z])
        rem[x]-=c;rem[y]-=c;rem[z]-=c
        if c!=m or min(j%P,P-j%P)<=rad:
            core[j]=(x,y,z,c)
            for i in (x,y,z):pool[i]+=c
    todo=+rem;pool+=todo
    return core,todo,pool
def configs():
    return sorted(product(range(-2,3),range(-2,3),range(-2,3),range(6)),key=lambda a:sum(map(abs,a[:3])))
def search(t,F,config,rad,bound,cap):
    core,todo,pool=build(t,F,config,rad)
    k=F[1]
    if sum(todo.values())>3*bound:return
    assert F[3]==1
    opt=defaultdict(list)
    same={}
    for x,y,z,c in core.values():
        if c:
            for i in (x,y,z):same[i]={x,y,z}
    for x,y in combinations_with_replacement(sorted(i for i in pool if i<k),2):
        z=x+y
        if x==y or z<k or z not in pool or y in same.get(x,()):continue
        a={x,y,z}
        for i in a:opt[i].append(a)
    def rec(pool,need,left):
        nonlocal cap
        if not need:return []
        if cap<=0 or len(need)>left*3:return
        cap-=1
        choices=min(([a for a in opt[x] if a<=pool] for x in need),key=len)
        for a in sorted(choices,key=lambda a:-len(a&need)):
            extra=set().union(*(same[x] for x in a-need))
            res=rec(pool-a,(need|extra)-a,left-1)
            if res is not None:return [tuple(sorted(a))]+res
    res=rec(set(pool),set(todo),bound)
    if res is not None:
        used=set(i for a in res for i in a)
        return sorted(j for j,(x,y,z,c) in core.items() if not c or x in used),sorted(res)
if __name__=='__main__':
 for r in (1,13):
    for h in ([0,1] if r==1 else [0]):
        t=2*P+h
        best=10
        for rad,op,config in product([1,2,3],range(3) if r==1 else range(1,5),configs()):
            F=get(r,t,op)
            if not F:continue
            R=search(t,F,config,rad,best-1,500)
            if R is not None:
                print(r,h,rad,op,config,R,flush=True)
                best=len(R[1])
                if best<=2:break
