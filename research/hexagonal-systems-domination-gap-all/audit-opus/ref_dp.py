# Referee's own re-derivation of the cut DP, vector closure, and the two potential tests.
import json, itertools, sys
INF=10**9
X,A,B,C,D,Y=range(6)  # cycle x,a,b,c,d,y
EDGES=[(X,A),(A,B),(B,C),(C,D),(D,Y),(Y,X)]
NB={v:set() for v in range(6)}
for u,v in EDGES: NB[u].add(v); NB[v].add(u)
EXITS={'E':[], 'A':[(A,B)], 'S':[(B,C)], 'R':[(C,D)], 'F':[(A,B),(C,D)]}
ST={'ord':['uu','uc','cu','cc','xc','cx','xx'], 'ind':['uu','uc','cu','cc','xc','cx']}
def raw(mode,letter,childvecs):
    sts=ST[mode]; out=[]
    for s in sts:
        best=INF
        for r in range(5):
            for J in itertools.combinations([A,B,C,D],r):
                W=set(J)
                if s[0]=='x': W.add(X)
                if s[1]=='x': W.add(Y)
                if mode=='ind' and any(u in W and v in W for u,v in EDGES): continue
                M=set(W)
                for w in W: M|=NB[w]
                if s[0]=='c': M.add(X)
                if s[1]=='c': M.add(Y)
                exitv={v for e in EXITS[letter] for v in e}
                if any(v not in M and v not in exitv for v in range(6)): continue
                cost=len(J); ok=True
                for (p,q),cv in zip(EXITS[letter],childvecs):
                    tag=lambda v:'x' if v in W else ('c' if v in M else 'u')
                    cs=tag(p)+tag(q)
                    if cs not in sts: ok=False;break
                    cost+=cv[sts.index(cs)]
                if ok: best=min(best,cost)
        out.append(best)
    return out
def norm(mode,w):
    sts=ST[mode]; e=min(w[sts.index(k)] for k in ('cc','xc','cx'))
    assert e<INF
    return tuple(x-e if x<INF else INF for x in w), e
def close(mode,v):
    sts=ST[mode]; t=[v[sts.index('uu')], 1+v[sts.index('xc')], 1+v[sts.index('cx')]]
    if mode=='ord': t.append(2+v[sts.index('xx')])
    return min(t)
def closure(mode):
    E=norm(mode,raw(mode,'E',[]))
    vecs={E[0]}; frontier=[E[0]]
    while frontier:
        new=[]
        for v in list(vecs):
            for L in 'ASR':
                r=norm(mode,raw(mode,L,[v]))[0]
                if r not in vecs: vecs.add(r); new.append(r)
            for u in list(vecs):
                for pair in ((v,u),(u,v)):
                    r=norm(mode,raw(mode,'F',list(pair)))[0]
                    if r not in vecs: vecs.add(r); new.append(r)
        frontier=new
    return E,vecs
cert=json.load(open('../certificate.json'))
res={}
for mi,mode in enumerate(['ord','ind']):
    E,vecs=closure(mode)
    assert all(INF not in v for v in vecs), "infinite entry"
    md=cert['modes'][mi]; labels=md['labels']
    lab={tuple(p[1:]):p[0] for p in md['profiles']}
    print(mode,"closure size",len(vecs),"cert profiles",len(lab),"same set:",set(lab)==vecs)
    # label-level transitions well defined?
    T={}
    for L in 'ASR':
        for v in vecs:
            r,e=norm(mode,raw(mode,L,[v])); k=(L,lab[v]); val=(lab[r],e)
            assert T.setdefault(k,val)==val, ("label transition not well-defined",mode,k)
    for v in vecs:
        for u in vecs:
            r,e=norm(mode,raw(mode,'F',[v,u])); k=('F',lab[v],lab[u]); val=(lab[r],e)
            assert T.setdefault(k,val)==val, ("F not well-defined",mode,k)
    r,e=norm(mode,raw(mode,'E',[])); T[('E',)]=(lab[r],e)
    # root closure claims
    for v in vecs:
        r,e=norm(mode,raw(mode,'S',[v])); assert e==1 and close(mode,r)==1, ("root S claim fails",mode,v)
    # compare with printed table
    for li,L in enumerate(labels):
        for ci,Z in enumerate('ASR'):
            assert tuple(md['unary'][li][ci])==T[(Z,L)], ("unary table mismatch",mode,L,Z)
        for cj,L2 in enumerate(labels):
            assert tuple(md['binary'][li][cj])==T[('F',L,L2)], ("binary mismatch",mode,L,L2)
    res[mode]=(labels,T,vecs,lab)
    print(mode,"transitions well-defined; printed tables match; root S charge 1 & close 1 everywhere")
oL,oT,_,_=res['ord']; iL,iT,_,_=res['ind']
p=cert['p']; q=cert['q']
assert all(x>=0 for r in p+q for x in r)
pairs=[(a,b) for a in oL for b in iL]
P=lambda a,b:p[oL.index(a)][iL.index(b)]; Q=lambda a,b:q[oL.index(a)][iL.index(b)]
n1=n2=0; tight=0
def test(z,kids,ores,ires):
    global n1,tight
    (a,g),(b,h)=ores,ires
    s1=sum(P(*k) for k in kids); s2=sum(Q(*k) for k in kids)
    assert 7*(h-g)+P(a,b)<=1+s1, ("p test fails",z,kids)
    assert 8*(h-g)+3*(z=='F')+Q(a,b)<=2+s2, ("q test fails",z,kids)
    n1+=1
test('E',[],oT[('E',)],iT[('E',)])
for z in 'ASR':
    for k in pairs: test(z,[k],oT[(z,k[0])],iT[(z,k[1])])
for k1 in pairs:
    for k2 in pairs: test('F',[k1,k2],oT[('F',k1[0],k2[0])],iT[('F',k1[1],k2[1])])
print("potential tests passed:",n1)
# sanity: whole-tree DP on words vs brute numbers
def dp(word,mode):
    pos=[0]
    def rec():
        L=word[pos[0]]; pos[0]+=1
        kids=[rec() for _ in EXITS[L]]
        r,e=norm(mode,raw(mode,L,[k[0] for k in kids]))
        return r, e+sum(k[1] for k in kids)
    assert word[0]=='S'
    pos[0]=1; t=rec(); r,e=norm(mode,raw(mode,'S',[t[0]]))
    return t[1]+e+close(mode,r)
bad=0
for line in open(sys.argv[1]):
    w,n,b,g,i=line.split()
    if w=='E': continue
    if dp(w,'ord')!=int(g) or dp(w,'ind')!=int(i): bad+=1; print("DP mismatch",w)
print("whole-tree DP vs census/SAT on bin words: mismatches",bad)
