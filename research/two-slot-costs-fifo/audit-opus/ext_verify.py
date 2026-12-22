"""Second check of the extension. (1) lower certificate, exact quadratics on the whole interval, physical page names;
(2) brute simulation of rule R4 against exact offline DP on random and greedy inputs with 3..6 pages;
(3) an explicit offline cycle showing R4 is no better than (3+w)/2."""
import json,random
from fractions import Fraction as F
from itertools import permutations
rows=json.load(open('ext_lower_18_5.json')); l,h=F(3),F(18,5); n=0
rb={'0':(0,0,0),'1':(F(3,2),F(1,2),0),'w':(0,F(3,2),F(1,2))}
def nonneg(q):
    ev=lambda w:q[0]+q[1]*w+q[2]*w*w
    v=-F(q[1])/(2*q[2]) if q[2]>0 else l
    return ev(l)>=0 and ev(h)>=0 and (not l<v<h or ev(v)>=0)
def line(u,v):
    s=(v-u)/(h-l); return (u-l*s,s)
for V,*J in rows:
    assert V
    for x,y,u,v in V: assert x!=y and F(u)>=0 and F(v)>=0
    for a in (0,1):
        new='mec' if a==0 else 'cme'
        assert 0<=J[a]<len(rows) and rows[J[a]][0]
        for x,y,u,v in rows[J[a]][0]:
            g=(new[x],new[y]); ok=False; p1=line(F(u),F(v))
            for X,Y,U,Z in V:
                s=('cem'[X],'cem'[Y]); p0=line(F(U),F(Z))
                for t,b in ([(s,'0')] if 'm' in s else [(('m',s[1]),'1'),((s[0],'m'),'w')]):
                    if t==g:
                        on=(1,0) if a==0 else (0,1); r=rb[b]
                        ok|=nonneg((p0[0]-p1[0]-r[0]+on[0],p0[1]-p1[1]-r[1]+on[1],-r[2]))
            assert ok; n+=1
print('lower certificate rows',len(rows),'obligations',n,'max initial potential',max(max(F(e[2]),F(e[3])) for e in rows[0][0]))
def sim(w,N,T,rng,greedy):
    c,d=0,1; m=2; s=0; A=F(0); C=list(permutations(range(N),2)); INF=F(10**9)
    V={q:(F(0) if q==(0,1) else INF) for q in C}; worst=F(-99)
    for _ in range(T):
        def step(r):
            if r in (c,d): return c,d,m,s,F(0)
            a=int(r==m and s==0); t=(s+1)%4 if r==m else [2,2,3,0][s]
            return (r,d,c,t,F(1)) if a==0 else (c,r,d,t,w)
        def serve(r):
            U={q:INF for q in C}
            for q,v in V.items():
                if v>=INF: continue
                if r in q: U[q]=min(U[q],v)
                else:
                    for q2,k in (((r,q[1]),1),((q[0],r),w)): U[q2]=min(U[q2],v+k)
            return U
        if greedy and rng.random()<.9:
            r=max(range(N),key=lambda r:(step(r)[4]-(3+w)/2*(min(serve(r).values())-min(V.values())),rng.random()))
        else: r=rng.randrange(N)
        V=serve(r); c,d,m,s,x=step(r); A+=x
        worst=max(worst,A-(3+w)/2*min(V.values()))
    return worst,A/min(V.values())
rng=random.Random(5)
for w in (F(3),F(33,10),F(18,5),F(6),F(15)):
    z=[sim(w,N,400,rng,g) for N in (3,4,5,6) for g in (0,1) for _ in range(6)]
    print('w',w,'max A-(3+w)/2 OPT =',float(max(a for a,_ in z)),'largest ratio seen',float(max(b for _,b in z)),'factor',float((3+w)/2),'bound',float(10+2*(w-3)))
# (3) cheap-only offline on the pure "request the last evicted page" input, 3 pages
c,d,m,s=0,1,2,0; V={(0,1):0,(0,2):0,(1,0):0,(1,2):0,(2,0):0,(2,1):0}; on=[0,0]
for t in range(4000):
    r=m; U={}
    for q,v in V.items():
        q2,k=(q,0) if r in q else ((r,q[1]),1)
        U[q2]=min(U.get(q2,10**9),v+k)
    V=U; a=int(s==0); on[a]+=1; s=(s+1)%4
    if a==0: c,m=r,c
    else: d,m=r,d
print('4000 steps: online cheap,dear =',on,' offline cheap-only cost =',min(V.values()))
