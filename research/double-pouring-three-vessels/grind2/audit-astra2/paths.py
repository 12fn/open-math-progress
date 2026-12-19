"""Produce and independently replay a legal word for each in-band family
at the unique missing q and e=11. The replay needs only the three row files.
Letters A,B,C choose the pair by the index of the untouched vessel.
"""
from pathlib import Path
from collections import Counter
import sys
q=688650664411
n=q<<11
B=1<<37

if not __debug__:
    raise SystemExit('Run with Python assertions enabled')

def states():
    for name in ('chains','more','last'):
        for line in Path('../'+name+'.txt').read_text().splitlines():
            L,R,a,p,d=map(int,line.split())
            if L*B<=10000*q<=R*B:
                b=a*(n*p//d)-n*(a*p//d)
                yield (a,b,n-a-b)

def replay(words):
    pool=list(states())
    assert len(pool)==1735 and len(set(pool))==1547
    assert set(words)==set(pool)
    for state,word in words.items():
        assert 0<=len(word)<=48 and min(state)>0 and sum(state)==n
        v=list(state)
        for letter in word:
            u='ABC'.index(letter)
            i,j=(u+1)%3,(u+2)%3
            if v[i]>v[j]:i,j=j,i
            assert 0<v[i]<v[j]
            v[i],v[j]=2*v[i],v[j]-v[i]
        assert len(set(v))<3 and min(v)>0 and sum(v)==n
    print(len(words),'words, depths',sorted(Counter(map(len,words.values())).items()))

def produce(state):
    from negative49 import path
    a=state[0]
    def affines(data,L,R,left):
        # Return a value y on the reversal interval and the following word.
        for i in range(3):
            u,v=data[i-2],data[i-1]
            D=u[1]-v[1]; A=v[0]-u[0]
            if D<0:u,v,D,A=v,u,-D,-A
            if D:
                pivot,rest=divmod(A,D)
                if not rest and L<=pivot<=R:
                    start=prefix(pivot)
                    if start is not None:return start,''
                ranges=((L,min(R,pivot-int(not rest)),u,v),(max(L,pivot+1),R,v,u))
            elif A>0:ranges=((L,R,u,v),)
            elif A<0:ranges=((L,R,v,u),)
            else:
                for pivot in range(L,R+1):
                    start=prefix(pivot)
                    if start is not None:return start,''
                continue
            if not left:continue
            for l,r,small,big in ranges:
                if l>r:continue
                updated=list(data)
                updated[data.index(small)]=(2*small[0],2*small[1])
                updated[data.index(big)]=(big[0]-small[0],big[1]-small[1])
                res=affines(updated,l,r,left-1)
                if res is not None:return res[0],'ABC'[i]+res[1]
    def prefix(y):
        w,rem=divmod(raw-y,a)
        if rem:return
        moves=path(k,m,j,w)
        if moves is None:return
        return ''.join('ABC'[labels[3-i-h]] for i,h in moves)
    for used in range(48,-1,-1):
        for k in range(used+1):
            j=used-k
            x=a<<j
            t=n-x
            if t<2:continue
            T=1<<k
            span=T*(x-a)
            for side in (1,2):
                labels=(0,side,3-side)
                v=T*state[side]
                for y in (x,t//2):
                    if y>=t or (y!=x and t!=2*y):continue
                    for m in range(max(0,-((span+y-v)//t)),min(T,(v-y)//t+1)):
                        raw=v-m*t
                        hit=prefix(y)
                        if hit is not None:return hit,False
                if used==48:continue
                upper=min(x,t)-1
                for m in range(max(0,-((span+upper-v)//t)),min(T,(v-1)//t+1)):
                    raw=v-m*t
                    left=max(1,raw-span);right=min(raw,upper)
                    if left>right:continue
                    res=affines([(x,-1),(0,2),(t,-1)],left,right,47-used)
                    if res is not None:
                        trans=str.maketrans('ABC',''.join('ABC'[r] for r in labels))
                        return res[0]+('C'+res[1]).translate(trans),True
    raise AssertionError(state)

if __name__=='__main__':
    target=Path('paths.txt')
    if '--generate' in sys.argv:
        from negative49 import path
        count=0
        with target.open('w') as f:
            for s in sorted(set(states())):
                word,rev=produce(s)
                print(*s,word,file=f)
                count+=rev
                path.cache_clear()
        print('words using a reversal',count)
    words={}
    for line in target.read_text().splitlines():
        a,b,c,word=line.split()
        words[int(a),int(b),int(c)]=word
    replay(words)
