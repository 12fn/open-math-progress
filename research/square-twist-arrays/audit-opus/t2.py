from mirror import *
from itertools import product
import random,time,sys
random.seed(7)
def acc(p):
    r=[F(0)]
    for d in p:r.append(r[-1]+F(d))
    return r
def test(px,py,mar,k=1,N=300,sat=True):
    t=time.time();m=Mirror(acc(px),acc(py),tuple(map(F,mar)),k);nb=len(m.pl)
    M,n=len(py)+1,len(px)+1;assert nb==2*M*n+M+n
    ws=list(product((0,1),repeat=nb)) if nb<=12 else [[random.randint(0,1) for _ in range(nb)] for _ in range(N)]
    big=m
    need=(F(k)+1)/2+1
    if any(F(q)<need for q in mar):
        big=Mirror(acc(px),acc(py),tuple(max(F(q),need+1) for q in mar),k)
        def inside(p,c): return all((p[i][0]-p[i-1][0])*(c[1]-p[i-1][1])-(p[i][1]-p[i-1][1])*(c[0]-p[i-1][0])>0 for i in range(len(p)) if p[i]!=p[i-1])
        mp={}
        for a,p in enumerate(m.P):
            c=(sum(v[0] for v in p)/len(p),sum(v[1] for v in p)/len(p))
            h=[b for b,q in enumerate(big.P) if inside(q,c)];assert len(h)==1 and big.kind[h[0]]==m.kind[a];mp[a]=h[0]
    for w in ws:
        if big is m: m.verify(dict(zip(m.pl,w)))
        else:
            sg={mp[e]:v for e,v in zip(m.pl,w)};L=big.verify(sg)
            lt={}
            for a,b in m.pairs:
                x,y=mp[a],mp[b];lt[(a,b)]=L[(x,y)] if x<y else not L[(y,x)]
            m.checkpairs(lt)
            for S in m.cells:
                assert sorted(sum(lt[(a,b)] if a<b else not lt[(b,a)] for a in S if a!=b) for b in S)==list(range(len(S)))
            for e,v in zip(m.pl,w):
                for x,y in m.forced(e,v): assert lt[(x,y)] if x<y else not lt[(y,x)]
    r=''
    if sat:
        S=m.solver();c=0;W=ws if nb<=12 else ws[:60]
        for w in W: c+=m.solve(S,dict(zip(m.pl,w)))
        r=f'SAT {c}/{len(W)}'
    print(f'{M}x{n} px={[str(F(x)) for x in px]} py={[str(F(x)) for x in py]} mar={[str(F(x)) for x in mar]} k={k} construction ok on {len(ws)} words',r,m.stats,round(time.time()-t,1),flush=True)
f=F
test([],[],(2,2,2,2)); test([],[],(5,f(11,10),f(3,2),3))
for p in (4,3,f(7,2),f(10,3)): test([p],[],(2,2,2,2))
for p in (4,3,f(13,4)): test([p],[p],(2,2,2,2))
test([3],[4],(f(5,4),2,3,f(9,8)))
test([3,4],[3],(2,2,2,2)); test([f(7,2),3],[f(10,3),3],(2,f(3,2),f(5,4),5))
for p in (4,3,f(17,5)): test([p]*2,[p]*2,(2,)*4)
test([3,f(7,2),3],[f(16,5),3,4],(2,3,f(6,5),2))
test([4]*3,[4]*3,(2,)*4,N=100); test([3]*3,[3]*3,(2,)*4,N=100)
for k in (f(3,2),2,f(10,9),3):
    t=f(k)+2
    test([],[],(6,6,6,6),k); test([t],[],(6,6,6,6),k); test([t],[t],(6,6,6,6),k); test([t,t+f(1,3)],[t,t],(6,)*4,k); test([t+f(1,2),t],[t+1,t+f(1,7)],((f(k)+1)/2+f(1,5),)*4,k)
test([4,4],[4,4],(4,)*4,2)
