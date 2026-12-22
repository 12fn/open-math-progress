"""Referee checks on finite pieces: definitions, record injection, super/sub-multiplicativity,
true local blocks, insertion identity. Own code; the only author data is the atlas (matched in mytile.py)."""
import sys,itertools,math
from collections import defaultdict,Counter
import networkx as nx
from strips import lat,bounds
def A_dp(edges,verts=None):
    """product over components of T(1,0) by deletion/contraction on a vertex frontier"""
    G=nx.Graph(edges); 
    if verts: G.add_nodes_from(verts)
    out=1
    for c in nx.connected_components(G):
        H=G.subgraph(c); order=sorted(c,key=lambda v:(v[1],v[2],v[0]))
        done=set();fr=[];S={():1}
        for idx,v in enumerate(order):
            if v not in fr: fr.append(v);S={s+(max(s,default=-1)+1,):x for s,x in S.items()}
            for u in H[v]:
                if u in done: continue
                if u not in fr: fr.append(u);S={s+(max(s,default=-1)+1,):x for s,x in S.items()}
                a,b=fr.index(v),fr.index(u);T=defaultdict(int)
                for s,x in S.items():
                    if s[a]==s[b]: continue
                    T[s]+=x
                    m={};T[tuple(m.setdefault(s[b] if c==s[a] else c,len(m)) for c in s)]+=x
                S=T
            a=fr.index(v);T=defaultdict(int);fin=len(fr)==1
            for s,x in S.items():
                if not fin and s.count(s[a])==1: continue
                m={};T[tuple(m.setdefault(c,len(m)) for i,c in enumerate(s) if i!=a)]+=x
            S=T;fr.pop(a);done.add(v)
        assert set(S)=={()};out*=S[()]
    return out
def brute(edges,root):
    """all orientations; keep acyclic with root the only source. returns list of head-direction dicts"""
    es=list(edges);V={v for e in es for v in e};res=[]
    for bits in itertools.product((0,1),repeat=len(es)):
        ind=dict.fromkeys(V,0);out=defaultdict(list)
        for (u,v),b in zip(es,bits):
            if b:u,v=v,u
            out[u].append(v);ind[v]+=1
        if ind[root] or sum(d==0 for d in ind.values())!=1: continue
        q=[root];k=0
        while q:
            u=q.pop();k+=1
            for v in out[u]:
                ind[v]-=1
                if ind[v]==0:q.append(v)
        if k==len(V): res.append(bits)
    return es,res
def lift(t,m,n,x0=0,y0=0): return [[(a,x+i,y+j) for a,x,y in t] for i in range(x0,x0+m) for j in range(y0,y0+n)]
def nbrs(adj):
    d=defaultdict(list)
    for a,b,x,y in adj:d[a].append((b,x,y))
    return d
def Grect(name,m,n):
    fs,adj,b=lat(name);V={(a,i,j) for a in range(b) for i in range(m) for j in range(n)}
    E={tuple(sorted((v,(c,v[1]+x,v[2]+y)))) for v in V for c,x,y in nbrs(adj)[v[0]] if (c,v[1]+x,v[2]+y) in V}
    return V,sorted(E),b
def faceedges(faces): return sorted({tuple(sorted((f[i-1],f[i]))) for f in faces for i in range(len(f))})
def Hrect(name,m,n):
    fs,adj,b=lat(name);F=[g for f in fs for g in lift(f,m,n)];return F,faceedges(F),b
if __name__=='__main__':
    TRI=3**1.5*math.gamma(1/3)**9/(2*math.pi)**5
    print('Baxter value',TRI)
    print('--- brute force orientations vs DP, root independence, record injection')
    for name,k in [('S',4),('T',5),('mT',3),('tS',3),('tdT',2),('dtS',5),('dmT',3),('Q',3),('dmmT',2)]:
        fs,adj,b=lat(name);F=[g for f in fs for g in lift(f,2,2)]
        # grow a disc of faces with at most 17 edges
        sel=[F[0]]
        while True:
            c=[g for g in F if g not in sel and len(set(map(tuple,faceedges([g])))&set(map(tuple,faceedges(sel))))>=1 and len(faceedges(sel+[g]))<=17]
            # keep simply connected: Euler V-E+F=1
            c=[g for g in c if len({v for f in sel+[g] for v in f})-len(faceedges(sel+[g]))+len(sel)+1==1]
            if not c:break
            sel.append(c[0])
        E=faceedges(sel);V={v for e in E for v in e};roots=sorted(V)[:2]+sorted(V)[-1:]
        cnt=[]
        for r in roots:
            es,res=brute(E,r);ix={e:i for i,e in enumerate(es)}
            def rec(bits):
                o=[]
                for f in sel:
                    s=0
                    for i in range(len(f)):
                        u,v=f[i-1],f[i]
                        s+= (bits[ix[(u,v)]]==0) if (u,v) in ix else (bits[ix[(v,u)]]==1)
                    o.append(s)
                return tuple(o)
            recs={rec(x) for x in res};cnt.append((len(res),len(recs)))
        d=A_dp(E);p=math.prod(len(f)-1 for f in sel)
        assert all(c==(d,d) for c in cnt),(name,cnt,d);print(name,'faces',[len(f) for f in sel],'edges',len(E),'A',d,'face product',p,'records injective, 3 roots agree')
    print('--- supermultiplicative G, submultiplicative H, and bracketing of certified intervals')
    dual=dict(T='dT',dT='T',S='S')
    for name in ['S','T','mT','tS','tdT','dT','E','Q','mmT','tmT','H','dtS','dtdT','dmT','dE','dtmT']:
        b=lat(name)[2];mx={1:6,2:5,3:4,4:4,6:3}.get(b,2);a={};h={};mxn=mx
        for m in range(1,mx+1):
            for n in range(1,mx+1):
                if m*n*b>36: continue
                V,E,_=Grect(name,m,n);a[m,n]=A_dp(E,V);F,E2,_=Hrect(name,m,n);h[m,n]=A_dp(E2)
        s1=all(a[m,n]*a[k,n]<=a[m+k,n] for m,n in a for k in range(1,mx) if (k,n) in a and (m+k,n) in a) and all(a[m,n]*a[m,k]<=a[m,n+k] for m,n in a for k in range(1,mx) if (m,k) in a and (m,n+k) in a)
        s2=all(h[m,n]*h[k,n]>=h[m+k,n] for m,n in h for k in range(1,mx) if (k,n) in h and (m+k,n) in h) and all(h[m,n]*h[m,k]>=h[m,n+k] for m,n in h for k in range(1,mx) if (m,k) in h and (m,n+k) in h)
        lo=max(x**(1/(b*m*n)) for (m,n),x in a.items());hi=min(x**(1/(b*m*n)) for (m,n),x in h.items())
        L,U=bounds[name]['L']/1e6,bounds[name]['U']/1e6
        ok=lo<U and hi>L
        print(f'{name:5s} b={b} sizes={len(a)} super={s1} sub={s2} rect lower {lo:.6f} rect upper {hi:.6f} certified ({L:.6f},{U:.6f}) consistent={ok}',flush=True)
        assert s1 and s2 and ok
        if name=='T': assert lo<TRI<hi and L<TRI<U; print('   Baxter inside both')
    v=(9*TRI)**(1/3);print('dual (3,12,12) from Baxter',v,'interval from T',(9*3.560429)**(1/3),(9*3.810667)**(1/3))
    print('--- local blocks on the true lattice')
    for name,big,other in [('tmT',12,None)]:
        fs,adj,b=lat(name);F=[(k,i,j) for k in range(len(fs)) for i in range(-3,4) for j in range(-3,4)]
        geo={t:[(a,x+t[1],y+t[2]) for a,x,y in fs[t[0]]] for t in F}
        ef=defaultdict(list)
        for t,g in geo.items():
            for i in range(len(g)): ef[frozenset((g[i-1],g[i]))].append(t)
        dod=next(t for t in F if len(fs[t[0]])==12 and t[1:]==(0,0));g=geo[dod]
        ring=[next(u for u in ef[frozenset((g[i-1],g[i]))] if u!=dod) for i in range(12)]
        assert [len(fs[r[0]]) for r in ring] in ([4,6]*6,[6,4]*6)
        good=[]
        for s in range(12):
            ch=[ring[(s+i)%12] for i in range(5)]
            if [len(fs[c[0]]) for c in ch]!=[4,6,4,6,4]: continue
            good.append(len({c[0] for c in ch})==5)
            faces=[geo[dod]]+[geo[c] for c in ch];assert all(set(faces[0])&set(faces[i])&set(faces[i+1]) for i in range(1,5))
        print('4,6,12: chains S-H-S-H-S around dodecagon using each face class once:',good)
        # star constraints straight from vertices of the block
        sz=[12]+[4,6,4,6,4];n=0
        full=[]
        for v in {v for f in faces for v in f}:
            inc=[i for i,f in enumerate(faces) if v in f]
            if len(inc)==3: full.append(inc)
        for lab in itertools.product(*[range(1,s) for s in sz]):
            if any(all(lab[i]==1 for i in q) or all(lab[i]==sz[i]-1 for i in q) for q in full): continue
            n+=1
        print('interior vertices',len(full),'allowed tuples',n,'realised by orientations',A_dp(faceedges(faces)),'conjecture needs <',7245)
        assert n==7147
    for name,sm,bg in [('dtdT',3,12),('dtS',4,8),('dtmT',4,12)]:
        fs,adj,b=lat(name);T=[(k,i,j) for k in range(len(fs)) for i in range(-4,5) for j in range(-4,5)]
        geo={t:[(a,x+t[1],y+t[2]) for a,x,y in fs[t[0]]] for t in T};at=defaultdict(list)
        for t,g in geo.items():
            for v in g: at[v].append(t)
        deg=Counter(a for a,*_ in adj)
        groups={v:at[v] for v in at if deg[v[0]]==sm and len(at[v])==sm and max(map(abs,v[1:]))<=3}
        # every triangle in exactly one group
        cen=[g for t,g in geo.items() if t[1:]==(0,0)];assert all(sum(deg[v[0]]==sm for v in g)==1 for g in cen)
        G=[geo[t] for t in next(iter(groups.values()))]
        M=sum(1 for l in itertools.product((1,2),repeat=sm) if len(set(l))>1);assert A_dp(faceedges(G))==M
        per_vertex=(len(fs)/sm)/b;print(name,'groups per dual vertex',per_vertex,'M',M,'bound',M**per_vertex)
        if name!='dtmT':
            c=next(v for v in at if deg[v[0]]==bg and v[1:]==(0,0));near={next(v for v in geo[t] if deg[v[0]]==sm) for t in at[c]}
            assert all(sum(t in at[c] for t in at[v])==2 for v in near)
            cl=[geo[t] for v in near for t in at[v]];touch={u for v in near for t in at[v] for u in geo[t] if deg[u[0]]==bg}
            others={u for u in touch if u!=c};per=sum(1 for k in range(b) if deg[k]==bg)/b
            real=A_dp(faceedges(cl))
            # count tuples honestly: all small-group tuples violating nothing incl. all large vertices fully inside
            print('  cluster groups',len(near),'M^t-1',M**len(near)-1,'realised',real,'conflicts incl self',1+len(others),'large vertices/dual vertex',per,'clusters >=',per/13)
            assert real<=M**len(near)-1 and 1+len(others)<=13
    print('--- insertion identity on triangular patches')
    for m,n in [(2,2),(3,3),(4,3)]:
        V,E,_=Grect('T',m,n);a=A_dp(E,V);Gt=nx.Graph(E);tr=[t for t in itertools.combinations(sorted(V),3) if all(Gt.has_edge(*p) for p in itertools.combinations(t,2))]
        E2=E+[(('c',i+0,0) if 0 else (9,t[0][1]+.3,t[0][2]+i*1e-3),u) for i,t in enumerate(tr) for u in t]
        assert len(tr)==2*(m-1)*(n-1) and A_dp(E2)==a*3**len(tr);print(m,n,len(tr),a,'x 3^k ok')
