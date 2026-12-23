# Exact integer/rational tests of the special classes, with hill climbing on K/R. Own code.
import random,sys,itertools
from fractions import Fraction as Q
def KR(C,old,new):
    n=len(old);x=[0]*n;y=[0]*n
    for k,i in enumerate(old):x[i]=k
    for k,i in enumerate(new):y[i]=k
    K=0;b=[0]*n
    for i in range(n):
        for j in range(n):
            if x[i]<x[j] and y[i]>y[j]:K+=C[i][j];b[i]+=C[i][j];b[j]-=C[i][j]
    return K,sum(map(abs,b))
def scale(D,m):return [[m[i]*m[j]*D[i][j] for j in range(len(m))] for i in range(len(m))]
def ultra(n,R,st=None):
    D=[[0]*n for _ in range(n)]
    def rec(S,h):
        if len(S)<2:return
        T=[[] for _ in range(R.randrange(2,4))]
        for i in S:R.choice(T).append(i)
        for a,b in itertools.combinations(T,2):
            for i in a:
                for j in b:D[i][j]=D[j][i]=h
        for t in T:rec(t,R.choice([0,h//2,h//7,max(0,h-1),R.randrange(h+1)]))
    rec(list(range(n)),1000);return D
def line(n,R):
    z=[R.choice([0,1,1000,R.randrange(1001)]) for _ in range(n)];return [[abs(a-b) for b in z] for a in z]
def classes(n,R):
    c=[R.randrange(R.choice([2,3,4])) for _ in range(n)];return [[int(a!=b) for b in c] for a in c]
def cycle(n,R):
    N=R.randrange(3,12);z=[R.randrange(N) for _ in range(n)];return [[(abs(a-b)*(N-abs(a-b))) for b in z] for a in z]
def star2(n,R): # two-part star: returns (heavy mass, W)
    return None
def climb(gen,n,R,steps,ratio2=False):
    m=[R.choice([0,1,1,5,100]) for _ in range(n)]
    if ratio2:C=[[0]*n for _ in range(n)];[C[i].__setitem__(j,R.choice([1,2])*m[i]*m[j]) for i in range(n) for j in range(i)];C=[[C[max(i,j)][min(i,j)] for j in range(n)] for i in range(n)];D=None
    else:D=gen(n,R);C=scale(D,m)
    old=list(range(n));new=old[:];R.shuffle(new);best=Q(0);cnt=0
    for _ in range(steps):
        N=new[:];M=m[:];E=D;C1=C
        t=R.random()
        if t<.6:i=N.pop(R.randrange(n));N.insert(R.randrange(n),i)
        elif not ratio2:
            if t<.85:M[R.randrange(n)]=R.choice([0,1,2,5,30,100,1000])
            else:E=gen(n,R)
            C1=scale(E,M)
        k,r=KR(C1,old,N);cnt+=1;assert 2*k<=3*r,(C1,N)
        if r and Q(k,r)>=best:best=Q(k,r);new,m,D,C=N,M,E,C1
    return best,cnt
def star(R):
    n=R.randrange(2,13);old=list(range(n));new=old[:]
    if R.random()<.4:new=new[1:]+new[:1]
    for _ in range(R.randrange(n)):i=new.pop(R.randrange(n));new.insert(R.randrange(n),i)
    if R.random()<.2:R.shuffle(new)
    m=[R.choice([0,1,1,R.randrange(20)]) for _ in old];W=[R.choice([0,1,1,R.randrange(20)]) for _ in old]
    x={v:k for k,v in enumerate(old)};y={v:k for k,v in enumerate(new)};L=S=0
    for v in old:
        A=[u for u in old if x[u]<x[v] and y[u]>y[v]];B=[u for u in old if x[u]>x[v] and y[u]<y[v]]
        L+=W[v]*sum(m[u] for u in A+B);S+=m[v]*abs(sum(W[u] for u in A)-sum(W[u] for u in B))+W[v]*abs(sum(m[u] for u in A)-sum(m[u] for u in B))
    assert 2*L<=3*S;return Q(L,S) if S else 0
def r0test(R):
    n=R.randrange(2,16);D=[];c=[R.randrange(R.choice([2,3,4])) for _ in range(n)];old=list(range(n));new=old[:];R.shuffle(new)
    if R.random()<.5:new=old[:];[new.insert(R.randrange(n),new.pop(R.randrange(n))) for _ in range(4)]
    k,r=KR([[int(a!=b) for b in c] for a in c],old,new);r0=0
    for q in set(c):
        P=[i for i,v in enumerate(old) if c[v]==q];T=[i for i,v in enumerate(new) if c[v]==q];r0+=sum(abs(a-b) for a,b in zip(P,T))
    assert 2*k<=2*r+r0 and r0<=r
R=random.Random(int(sys.argv[1]));res={}
for name,g,r2 in (('ultra',ultra,0),('line',line,0),('classes',classes,0),('cycle resistance',cycle,0),('product sandwich 1..2',None,1)):
    best=Q(0);tot=0
    for _ in range(150):b,c=climb(g,R.randrange(3,13),R,250,r2);best=max(best,b);tot+=c
    print(name,'instances',tot,'largest K/R',float(best),flush=True)
print('two-part star 60000, largest ratio',float(max(star(R) for _ in range(60000))))
for _ in range(30000):r0test(R)
print('K<=R+R0/2, R0<=R: 30000 ok')
for m in (1,3,10,40): # sharp families
    n=2*m+2;new=[n-1]+[v for r in range(m) for v in (2*r+2,2*r+1)]+[0];C=[[(m if (i-j)%2 else (1 if i!=j else 0)) for j in range(n)] for i in range(n)];k,r=KR(C,list(range(n)),new);assert (k,r)==((3*m+1)*m+2*m,2*(m+1)*m+4*m);C=[[(i-j)%2 for j in range(n)] for i in range(n)];k2,r2=KR(C,list(range(n)),new);print('family m',m,'K/R ultrametric q=m',k/r,'cut pseudometric',k2/r2)
