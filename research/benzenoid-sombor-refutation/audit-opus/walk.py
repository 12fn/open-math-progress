"""Attack 2/3: trace the centre walk on real boundaries and test each intermediate claim of sections 4 and 4a:
area identity, right turns, chord table, run lengths, permutation maximality, sorted expansion, per-arc bound."""
import random,itertools,sys
D6=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
det=lambda u,v:u[0]*v[1]-u[1]*v[0]
add=lambda u,v:(u[0]+v[0],u[1]+v[1])
def ok(P):
    adj=sum((x+1,y) in P for x,y in P)+sum((x,y+1) in P for x,y in P)+sum((x-1,y+1) in P for x,y in P)
    tri=sum(((x+1,y) in P)and((x,y+1) in P) for x,y in P)+sum(((x,y+1) in P)and((x-1,y+1) in P) for x,y in P)
    return len(P)-adj+tri==1,3*len(P)-adj
def boundary(P): # ccw list of (cell, direction of missing neighbour)
    c=max(P); d=0; assert add(c,D6[0]) not in P
    st=(c,d); out=[]
    while True:
        out.append((c,d)); w=add(c,D6[(d+1)%6])
        if w in P: # degree 3 vertex: go to that cell; the missing cell is same
            m=add(c,D6[d]); c=w; d=D6.index((m[0]-w[0],m[1]-w[1]))
        else: d=(d+1)%6
        if (c,d)==st: return out
def area2(V):
    x=y=0;s=0
    for u in V: s+=x*u[1]-y*u[0]; x+=u[0];y+=u[1]
    assert x==y==0; return s
import math
ang=lambda v:math.atan2(v[1]*math.sqrt(3)/2,v[0]+v[1]/2)%(2*math.pi)
def Tt(j): return sum((i+5)//6 for i in range(1,j+1))
stats=dict(n=0,b=0,k=0,c=0,e=0,perm=0)
def check(P):
    good,s=ok(P)
    if not good: return
    h=len(P); B=boundary(P); n=len(B); assert n==2*s
    # vertices: between edge i and i+1; degree 3 iff cell changes
    step=[None if B[i][0]==B[(i+1)%n][0] else (B[(i+1)%n][0][0]-B[i][0][0],B[(i+1)%n][0][1]-B[i][0][1]) for i in range(n)]
    W=[v for v in step if v]; assert len(W)==s-3
    assert area2(W)==2*h+1-s      # signed area n_i/2
    r=next(i for i in range(n) if step[i] is None); runs=[];cur=[]
    for t in range(1,n+1):
        v=step[(r+t)%n]
        if v: cur.append(v)
        elif cur: runs.append(cur);cur=[]
    assert max(map(len,runs),default=0)<=4
    cnt=[0]*5; ch=[]; gain=0
    for q in runs:
        cnt[len(q)]+=1
        for u,v in zip(q,q[1:]): assert D6.index(v)==(D6.index(u)-1)%6
        c=(sum(u[0] for u in q),sum(u[1] for u in q)); ch.append(c); gain+=[0,0,1,3,5][len(q)]
    _,f,g,c3,k=cnt; b=g+2*c3+3*k
    assert b==sum(1 for i in range(n) if step[i-1] and step[i])
    assert area2(ch)==area2(W)+gain
    srt=sorted(ch,key=ang); A=area2(srt); assert A>=area2(ch)
    if len(ch)<=7:
        assert max(area2(p) for p in itertools.permutations(ch))==A; stats['perm']+=1
    ex=[];nd={}
    for v in srt:
        if v in D6: ex.append(v)
        elif (v[0]//2,v[1]//2) in D6 and v[0]%2==v[1]%2==0: ex+= [(v[0]//2,v[1]//2)]*2
        else:
            i=next(i for i in range(6) if add(D6[i],D6[(i+1)%6])==v); nd[i]=nd.get(i,0)+1; ex+=[D6[i],D6[(i+1)%6]]
    ex.sort(key=ang); L1=s-3-c3-2*k; assert len(ex)==L1 and sum(nd.values())==g+k
    assert area2(ex)==A+sum(x*x for x in nd.values())
    assert 6*area2(ex)<=L1*L1 and area2(ex)<=2*(((L1+3)**2+3)//12)-2-L1
    # section 4 arcs. support normals between directions: marks
    lin=[lambda p:-p[1],lambda p:p[0],lambda p:p[0]+p[1],lambda p:p[1],lambda p:-p[0],lambda p:-p[0]-p[1]]
    # side travel directions for these supports, ccw: y min -> +x ; x max -> +y ; x+y max -> (-1,1) ; ...
    M=[max(l(p) for p in P) for l in lin]; miss=[(4,5),(5,0),(0,1),(1,2),(2,3),(3,4)]
    # corner vertex i of cell p between missing dirs miss[i]: it is after edge (p,miss[0])
    pos=[random.choice([i for i in range(n) if B[i][1]==miss[q][0] and lin[q](B[i][0])==M[q]]) for q in range(6)]
    assert all(step[i] is None for i in pos)
    rot=[(i-pos[0])%n for i in pos]; assert rot==sorted(rot) and len(set(rot))==6
    e=s-sum(M[i]+M[(i+3)%6]+1 for i in range(3)); assert e>=0
    Es=0;tot=0
    for q in range(6):
        i,j=pos[q],pos[(q+1)%6]; arc=[step[(i+t)%n] for t in range(1,(j-i)%n+1)]
        u,v=D6[q],D6[(q+1)%6]; x=y=0; I=0; m=0; St=[]
        for z in arc:
            if z is None: St.append(None); continue
            dx=det(z,v);dy=det(u,z); I+=dx*(2*y+dy); x+=dx;y+=dy; assert y>=0; St.append((dx,dy))
        m=sum(1 for t in range(len(arc)-1) if arc[t] and arc[t+1])
        ln=sum(1 for z in arc if z); E=ln-x-y; assert E>=0 and x>=0
        z=max(m-4*E,0); assert I>=z*(z+1)-2*E*E,(I,m,E); Es+=E; tot+=I
    assert Es==e
    N=sum(1 for x in range(-M[4],M[1]+1) for y in range(-M[0],M[3]+1) if -M[5]<=x+y<=M[2])
    assert tot==2*(N-h)+e
    assert Tt(max(b-4*e,0))<=N-h+e/2+e*e and h+Tt(b)<=(s*s+3)//12
    stats['n']+=1
    for a,v in (('b',b),('k',k),('c',c3),('e',e)): stats[a]=max(stats[a],v)
def exhaustive(H):
    lev={frozenset([(0,0)])}
    for h in range(2,H+1):
        nx=set()
        for P in lev:
            for p in P:
                for d in D6:
                    w=add(p,d)
                    if w not in P:
                        Q=set(P);Q.add(w);mx=min(x for x,_ in Q);my=min(y for _,y in Q); nx.add(frozenset((x-mx,y-my) for x,y in Q))
        lev=nx
        for P in lev: check(set(P))
        print('exhaustive h',h,len(lev),stats,flush=True)
exhaustive(7)
random.seed(5)
for trial in range(2500):
    h=random.randint(8,150); P={(0,0)}; bias=random.random()*3
    fr=lambda:[w for w in {add(p,d) for p in P for d in D6}-P]
    while len(P)<h:
        w=random.choice(fr()); nb=sum(add(w,d) in P for d in D6)
        if random.random()<math.exp(bias*(nb-3)): 
            P.add(w)
            if not ok(P)[0]: P.remove(w)
    check(P)
print('random shapes',stats)
