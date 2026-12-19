from base import *
import math,time
def mass(m,l):
    if l==-2:return 254<<(m-7)
    return (2**(m-3)*15 if l==-1 else 2**(m+1)-1+l)
def goal(m,l,w):
    N=mass(m,l)
    lo=(N+w-1)//w;hi=N//(w-3)
    if hi<lo:return
    k=min(hi,max(lo,round(N/(w-1.5))))
    # near uniform
    h=k*w-N
    js=[h//k+(u<h%k) for u in range(k)]
    for _ in range(k):
        i=random.randrange(k);j=random.randrange(k)
        if js[i]>0 and js[j]<3:js[i]-=1;js[j]+=1
    return tuple(sorted((w-j,j) for j in js))
def dice(n,k):
    # n units with capacity 3 per bin
    if k==0:return []
    return [n//k+(i<n%k) for i in range(k)]
def split(m,l,ls):
    # assign receiver to side, choose number of incoming movers. The mass contributed by the receiver
    # to its own side ranges over an interval according to the movers' heights.
    l1,l2=(l+1,0) if l>=0 else (l,l)
    target=mass(m-1,l1)
    L=list(ls); random.shuffle(L); L.sort(key=lambda t:-t[0])
    goalrem=random.randint(22,34)
    maxn=2**(m-3)
    items=[];s=0;room=[0,0]
    for b,j in L:
        a=2*m-j
        n=max(0,round((b-goalrem)/(a-1.5)))
        n=min(n,(b-10)//a,maxn-len(L)-room[0]-room[1])
        n=max(0,n)
        items.append([b,j,a,n])
        room[0]+=n
    # if marked count is nearly full at L8, give back a few
    if m<=9:
        while room[0]+len(L)>max(maxn*0.83,len(L)):
            k=max(range(len(L)),key=lambda i:items[i][3])
            if items[k][3]==0:break
            items[k][3]-=1;room[0]-=1
    # DP for all contributions to side 0
    def reach(items):
        sets=[1]
        for b,j,a,n in items:
            lo=max(0,n*(a-3));hi=min(b-1,n*a)
            mask=sets[-1]
            r=mask
            cnt=hi-lo
            while cnt:
                step=min(cnt,hi-lo-cnt+1)
                r|=r<<step;cnt-=step
            sets.append((r<<lo)|(r<<(b-hi)))
        return sets
    sets=reach(items)
    if not ((sets[-1]>>target)&1):
        if room[0]+len(L)==maxn:return
        # at least one extra cross move for granularity
        for i in random.sample(range(len(L)),len(L)):
            b,j,a,n=items[i]
            if b-(n+1)*(a-3)>=2 and n==0:
                items[i][3]+=1;room[0]+=1
                sets=reach(items)
                if (sets[-1]>>target)&1:break
                if room[0]+len(L)>=maxn:return
        else:return
    children=[[],[]];ops=[]
    for (b,j,a,n),mask in zip(items[::-1],sets[-2::-1]):
        cand=[]
        for side in [0,1]:
            for t in range(max(0,n*a-b+1),3*n+1):
                u=n*a-t
                take=u if side else b-u
                if target>=take and (mask>>(target-take))&1:
                    score=abs(t-1.5*n)+random.random()*5
                    if b-u<10:score+=(10-b+u)*2
                    cand.append((score,take,side,t))
        _,take,side,t=min(cand)
        target-=take
        moves=dice(t,n)
        r=b-n*a+t
        children[side].append((r,j))
        children[1-side].extend((a-i,i) for i in moves)
        if n:ops.append((side,r,j,moves))
    if max(map(len,children))>maxn//2:return
    return (m-1,l1,tuple(sorted(children[0]))),(m-1,l2,tuple(sorted(children[1]))),ops
cert={}
def find(key,tries=15):
    if key in cert:return True
    m,l,ls=key
    if m==7:
        for _ in range(tries):
            mv=attempt(l,ls,60)
            if mv:
                cert[key]=mv
                return True
        return False
    for i in range(tries):
        pair=split(m,l,ls)
        if pair is None:continue
        A,B,p=pair
        if find(A,6) and find(B,6):
            cert[key]=pair;return True
    return False
def trygoal(m,l,w,tries=5):
    for _ in range(tries):
        ls=goal(m,l,w)
        if not ls:return
        key=m,l,ls
        if find(key):return key
def run():
    random.seed(42)
    for m in range(7,13):
        for w in range(22, min(200, 2**(m//2+3)),3):
            start=time.time()
            key=trygoal(m,1,w,2)
            print(m,w,round(time.time()-start,3),bool(key),len(cert),flush=True)
if __name__=='__main__':run()
