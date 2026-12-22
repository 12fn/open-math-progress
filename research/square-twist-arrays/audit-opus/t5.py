from gen import *
random.seed(9);f=F
def strict(p,c):
    r=[(p[i][0]-p[i-1][0])*(c[1]-p[i-1][1])-(p[i][1]-p[i-1][1])*(c[0]-p[i-1][0]) for i in range(len(p)) if p[i]!=p[i-1]]
    if any(x==0 for x in r): return None if (all(x>=0 for x in r) or all(x<=0 for x in r)) else False
    return all(x>0 for x in r) or all(x<0 for x in r)
def restricted(name,n,l,w,t,R,small,N=100):
    t0=time.time()
    faces,kind,M=uniform(n,l,w,t,R)
    big=Gen(faces,kind,M)
    # small: chosen D's nearest the centre, all their P and Q
    cx=sum(v[0] for p in big.P for v in p)/sum(map(len,big.P));cy=sum(v[1] for p in big.P for v in p)/sum(map(len,big.P))
    def dist(f): p=big.P[f];return (sum(v[0] for v in p)/len(p)-cx)**2+M*(sum(v[1] for v in p)/len(p)-cy)**2
    Ds=sorted((f for f in range(len(faces)) if kind[f]=='D'),key=dist)[:small]
    vs={v for d in Ds for v in big.P[d]}
    keep=[f for f in range(len(faces)) if f in Ds or (kind[f]!='D' and any(v in vs for v in big.P[f]))]
    keep=[f for f in keep if kind[f]=='Q']+[f for f in keep if kind[f]=='P']+Ds
    m=Fold([faces[f] for f in keep],M,0)
    # align: big fold coordinates relative to keep[0]
    b2=Gen(faces,kind,M) if False else big
    A,tt=big.T[keep[0]]  # big root is Q so A orth; transform small by it
    def mapp(p): return (A[0]*p[0]+A[1]*p[1]+tt[0],A[2]*p[0]+A[3]*p[1]+tt[1])
    for i,f_ in enumerate(keep): assert [mapp(p) for p in m.G[i]]==big.G[f_]
    pts=[]
    for S,wh in m.where.items():
        for x0,x1,a,b,c,d in wh:
            while 1:
                q,r=F(random.randint(1,996),997),F(random.randint(1,990),991)
                lo=a+(c-a)*q;hi=b+(d-b)*q;p=mapp((x0+(x1-x0)*q,lo+(hi-lo)*r))
                z=[strict(g,p) for g in big.G]
                if None not in z: break
            SB=frozenset(i for i,v in enumerate(z) if v);assert {keep[i] for i in S}<=SB
            assert sum(-1 if kind[i]=='P' else 1 for i in SB)==1,"signed count (big patch too small?)"
            pts.append((S,SB))
    ps=sorted(set(pts),key=lambda q:(sorted(q[0]),sorted(q[1])));inv={f_:i for i,f_ in enumerate(keep)}
    for it in range(N):
        sg={e:random.randint(0,1) for e in big.pl};rule=big.order_rule(sg);lt={}
        for S,SB in ps:
            o=rule(SB);assert set(o)==set(SB) and len(o)==len(SB)
            o=[inv[x] for x in o if x in inv]
            for a,b in combinations(o,2):
                k,v=((a,b),True) if a<b else ((b,a),False)
                assert lt.setdefault(k,v)==v
        m.checkpairs(lt)
        for e in big.pl:
            if e in inv:
                for x,y in big.forced(e,sg[e]):
                    if x in inv and y in inv:
                        x,y=inv[x],inv[y];assert lt[(x,y)] if x<y else not lt[(y,x)]
    print(name,'ok',N,'words; small',m.stats,'max layers big',max(len(b) for _,b in ps),round(time.time()-t0,1),flush=True)
for n,R,sm in ((3,(8,8),3),(6,(7,7),6),(4,(6,6),4)):
    for t in ((3,f(7,2),6) if n!=4 else (1,f(5,4),2)):
        for l in (f(1,3),1,f(3,2),f(5,2),4,30):
            try: restricted(f'n={n} t={t} l={l}',n,l,1,t,R,sm,N=40)
            except AssertionError as e: 
                import traceback;tb=traceback.extract_tb(e.__traceback__)[-1];print(f'n={n} t={t} l={l} FAIL',tb.lineno,tb.line[:80],str(e)[:80],flush=True)
