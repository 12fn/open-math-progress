"""Dunce hat, Bing's house and an acyclic non-contractible 2-complex."""
import itertools as I, random
from collections import defaultdict
rnd=random.Random(11)
def close(fs): return {frozenset(c) for f in fs for r in range(1,len(f)+1) for c in I.combinations(f,r)}
def collapse(F,tries):
    for _ in range(tries):
        up=defaultdict(set)
        for f in F:
            for x in f:
                if len(f)>1: up[f-{x}].add(f)
        Y=set(F); st=[f for f in Y if len(up[f])==1]
        while st:
            i=rnd.randrange(len(st)); st[i],st[-1]=st[-1],st[i]; f=st.pop()
            if f not in Y or len(up[f])!=1: continue
            g=next(iter(up[f])); Y-={f,g}
            for h in (f,g):
                for x in h:
                    if len(h)>1:
                        k=h-{x}; up[k].discard(h)
                        if len(up[k])==1 and k in Y: st.append(k)
        if len(Y)==1: return True
    return False
def dup(F,v,c): return F|{(f-{v})|{c} for f in F if v in f}|{f|{c} for f in F if v in f}
def nfree(F):
    c=defaultdict(int)
    for f in F:
        for x in f: c[f-{x}]+=1
    return sum(c[f]==1 for f in F)
def rank(rows,p):
    piv={}; r=0
    for row in rows:
        row={k:v%p for k,v in row.items() if v%p}
        while row:
            k=min(row)
            if k not in piv:
                inv=pow(row[k],-1,p); piv[k]={a:b*inv%p for a,b in row.items()}; r+=1; break
            c=row[k]
            for a,b in piv[k].items():
                row[a]=(row.get(a,0)-c*b)%p
                if not row[a]: del row[a]
    return r
def betti(F,p):
    D=defaultdict(list)
    for f in F: D[len(f)].append(f)
    rk={}
    for d in D:
        if d>1: rk[d]=rank([{tuple(sorted(f-{x},key=str)):(-1)**i for i,x in enumerate(sorted(f,key=str))} for f in D[d]],p)
    return [len(D[d])-rk.get(d,0)-rk.get(d+1,0) for d in sorted(D)]
D=close([tuple(map(int,s)) for s in '135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238'.split()])
print("dunce hat: vertices whose single duplication gives a collapsible complex:",[v for v in range(1,9) if collapse(dup(D,v,9),400)],"free faces",nfree(D))
# Bing's house, 5x3 plan, two rooms, two chimneys, two panels, squares cut by a diagonal
sq=set()
def z(x,y,h): sq.add(((x,y,h),(x+1,y,h),(x+1,y+1,h),(x,y+1,h)))
def wx(x,y,h): sq.add(((x,y,h),(x,y+1,h),(x,y+1,h+1),(x,y,h+1)))
def wy(x,y,h): sq.add(((x,y,h),(x+1,y,h),(x+1,y,h+1),(x,y,h+1)))
X,Y=5,3; c1,c2=(1,1),(3,1)
for x in range(X):
    for y in range(Y):
        for h in range(3):
            if (h==1 and (x,y) in(c1,c2)) or (h==2 and (x,y)==c1) or (h==0 and (x,y)==c2): continue
            z(x,y,h)
for h in (0,1):
    for y in range(Y): wx(0,y,h); wx(X,y,h)
    for x in range(X): wy(x,0,h); wy(x,Y,h)
for (cx,cy),h in ((c1,1),(c2,0)): wx(cx,cy,h);wx(cx+1,cy,h);wy(cx,cy,h);wy(cx,cy+1,h)
wx(1,0,1); wx(3,0,0)     # one panel from each chimney to the outer wall
B=close([t for a,b,c,d in sq for t in ((a,b,c),(a,c,d))])
print("Bing's house: faces",len(B),"free faces",nfree(B),"Betti mod 2,3",betti(B,2),betti(B,3),"collapsible",collapse(B,5))
vs=sorted(next(iter(f)) for f in B if len(f)==1)
one=[v for v in vs if collapse(dup(B,v,('c',v)),6)]
print(" single duplications that collapse:",len(one),"of",len(vs),one[:6])
F=B
if not one:
    for k in range(1,len(vs)):
        v=vs[k-1]; F=dup(F,v,('c',v))
        if collapse(F,5): print(" collapses after duplicating",k,"vertices"); break
# presentation complex of <a,b | a^5=(ab)^2=b^3>, acyclic, pi_1 = binary icosahedral group, onto A5
mul=lambda p,q:tuple(q[i] for i in p); e=tuple(range(5)); inv=lambda p:tuple(p.index(i) for i in range(5))
def order(p):
    k,q=1,p
    while q!=e:q=mul(q,p);k+=1
    return k
A5=[p for p in I.permutations(e) if sum(p[i]>p[j] for i in e for j in e if i<j)%2==0]
a,b=next((p,q) for p in A5 for q in A5 if order(p)==5 and order(q)==3 and order(mul(p,q))==2)
G={'a':a,'b':b}
rel=[[('a',1)]*5+[('b',-1)]*3,[('b',1)]*3+[('b',-1),('a',-1)]*2]
tri=[]; lab={}
def setl(u,v,g): lab[(u,v)]=g; lab[(v,u)]=inv(g)
for s in 'ab': setl('*',s+'1',G[s]); setl(s+'1',s+'2',e); setl(s+'2','*',e)
for r,w in enumerate(rel):
    loop=['*']
    for s,o in w: loop+=[s+'1',s+'2','*'] if o==1 else [s+'2',s+'1','*']
    loop=loop[:-1]; n=len(loop); h=e; H=[]
    for i in range(n): H.append(h); h=mul(h,lab[(loop[i],loop[(i+1)%n])])
    assert h==e
    ring=[f'r{r}_{i}' for i in range(n)]
    for i in range(n):
        j=(i+1)%n; tri+=[(loop[i],loop[j],ring[i]),(loop[j],ring[i],ring[j]),(ring[i],ring[j],f'c{r}')]
        setl(loop[i],ring[i],inv(H[i])); setl(ring[i],loop[j],mul(H[i],lab[(loop[i],loop[j])])); setl(ring[i],ring[j],e); setl(ring[i],f'c{r}',e)
Q=close(tri)
def flat(F,l): return all(mul(l(x,y),l(y,w))==l(x,w) for f in F if len(f)==3 for x,y,w in [tuple(f)])
print("acyclic example: faces",len(Q),"Betti mod 2,3,5,7",[betti(Q,p) for p in(2,3,5,7)],"free",nfree(Q))
print(" A5 cocycle flat:",flat(Q,lambda x,y:lab[(x,y)]),"nontrivial holonomy orders",order(a),order(b),"collapsible found:",collapse(Q,20))
Q2=Q
vv=sorted(next(iter(f)) for f in Q if len(f)==1)
for v in vv: Q2=dup(Q2,v,v+"'")
st=lambda x:x.rstrip("'")
print(" all vertices doubled: faces",len(Q2),"pulled-back cocycle flat:",flat(Q2,lambda x,y:e if st(x)==st(y) else lab[(st(x),st(y))]),"Betti mod 2",betti(Q2,2) if len(Q2)<4000 else '-',"collapsible found:",collapse(Q2,5))
