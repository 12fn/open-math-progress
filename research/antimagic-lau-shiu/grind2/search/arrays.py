"""Optional regeneration of the small integer arrays used by low.py."""
import random,json
from low import needed
from even import odds

def build(h,y,r):
    a=2*r
    N=h*a
    G=[(h*(N-1)+y*(-1)**i)//2 for i in range(a)]
    for _ in range(100):
        V=list(range(N))
        random.shuffle(V)
        E=[sum(V[i*h:(i+1)*h])-G[i] for i in range(a)]
        idx=[0]*N
        for j,x in enumerate(V):idx[x]=j
        C=sum(map(abs,E))
        for z in range(1000*N):
            if C==0:return V
            x=random.randrange(N);j=idx[x];p=j//h
            w=random.choice([x-E[p],random.randrange(N),x-1,x+1])
            if w not in range(N):continue
            k=idx[w];q=k//h
            if p==q:continue
            d=w-x
            c=abs(E[p]+d)+abs(E[q]-d)-abs(E[p])-abs(E[q])
            if c<0 or (c==0 and (E[p] or E[q])):
                V[j],V[k]=w,x
                idx[x],idx[w]=k,j
                E[p]+=d;E[q]-=d
                C+=c
    raise ValueError(h,y,r)
def tune(n,d):
    N=2*n
    F=odds(N,n*(N-d))
    X=[2*N-1-i if N-1-i in F else i for i in range(N)]
    target=3*N-(d+5)//2
    assert sum(X)+2*N*(N-1)==N*target
    for trial in range(30):
        E=[x-target for x in X]
        A=[]
        for k in range(4):
            p=[0]*N
            for x,i in enumerate(random.sample(range(N),N) if k==1 else sorted(range(N),key=E.__getitem__,reverse=True)):
                p[i]=x;E[i]+=x
            A.append(p)
        pos=[[0]*N for _ in A]
        for p,q in zip(A,pos):
            for j,x in enumerate(p):q[x]=j
        C=sum(map(abs,E))
        for z in range(500*N):
            if not C:return [X]+A
            t=random.randrange(4);p=A[t];q=pos[t]
            x=random.randrange(N);i=q[x]
            w=random.choice([x-E[i],random.randrange(N),x-1,x+1])
            if w not in range(N):continue
            j=q[w]
            c=abs(E[i]+w-x)+abs(E[j]+x-w)-abs(E[i])-abs(E[j])
            if c<=0 or (c==2 and random.randrange(1000)==0):
                C+=c;E[i]+=w-x;E[j]+=x-w
                p[i],p[j]=w,x;q[w],q[x]=i,j
    raise ValueError(n,d)
if __name__=='__main__':
    random.seed(17)
    with open('new_groups.jsonl','x') as out:
        for h,y,r in needed():
            print(json.dumps([h,y,r,build(h,y,r)]),file=out)
    with open('new_tunes.jsonl','x') as out:
        for n in sorted(set(range(9,31,2))|set(range(18,59,4))):
            for d in range(1,2*n,2):
                if n<(2-n%2)*d and d<n*(2 if n%2 else 1):
                    print(json.dumps([n,d,tune(n,d)]),file=out)
