# Written by the first AI referee before that session opened our programs. Published unchanged apart from this header.
# Usage: lem.py SEED ROUNDS (do not use python -O)
import random,sys
seed=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(seed)
from collections import Counter
cnt=Counter()
def know(calls,people):
    K={v:{v} for v in people}; at=[]
    for c in calls:
        U=set().union(*[K[v] for v in c]) if c else set()
        for v in c: K[v]=U
        at.append(U)
    return K,at
def reach(calls,people):  # B_t: people reached from call t, by direct token simulation; also set of calls reached
    out=[];rc=[]
    for t in range(len(calls)):
        S=set(calls[t]); R={t} if calls[t] else set()
        for j in range(t+1,len(calls)):
            if S&set(calls[j]): S|=set(calls[j]); R.add(j)
        out.append(S);rc.append(R)
    return out,rc
def ownpath(calls,v):
    """all (a,b,holders) : path from e_a to e_b carried by others; holders list call index->holder"""
    e=[t for t in range(len(calls)) if v in calls[t]]; res=[]
    for ai,ea in enumerate(e):
        par={u:None for u in calls[ea] if u!=v}; when={u:ea for u in par}
        got={u:(ea,None) for u in par}
        for t in range(ea+1,len(calls)):
            mem=[u for u in calls[t] if u!=v]; h=[u for u in mem if u in got]
            if t in e:
                if h:
                    # reconstruct chain ending with holder h0 in call t
                    z=random.choice(h); chain=[]; x=z; end=t
                    while x is not None:
                        st,p=got[x]; chain.append((st,end,x)); end=st; x=p
                    res.append((ai,e.index(t),chain[::-1],e))
            if h:
                p=random.choice(h)
                for u in mem:
                    if u not in got: got[u]=(t,p)
    return res
def remove(calls,people,v,op):
    a,b,chain,e=op; new=[[u for u in c if u!=v] for c in calls]; s=len(e)-1
    def holder(t):
        c=[x for (st,en,x) in chain if st<=t<=en]; return random.choice(c)
    subs={}
    for i in range(1,s):
        if i<=a: w=random.choice([u for u in calls[e[i-1]] if u!=v])
        elif i<b: w=holder(e[i])
        else: w=random.choice([u for u in calls[e[i+1]] if u!=v])
        c=new[e[i]]
        if w in c:
            cnt['sub already in']+=1
            w=random.choice([u for u in people if u!=v and u not in c])
        c.append(w)
    return [c if len(c)>=2 else [] for c in new]
def randsched(n,k,m,full):
    P=list(range(n)); w=[random.random()**random.choice([0,1,3]) +1e-3 for _ in P]; C=[]
    mode=random.random()
    for t in range(m):
        sz=k if full else random.choice([k,k,k,random.randint(0,k)])
        if sz==1: sz=0
        if mode<.4: C.append(random.sample(P,sz))
        elif mode<.7: C.append(sorted(P,key=lambda x:random.random()**(1/w[x]))[-sz:] if sz else [])
        else: # noisy hub: few hubs, collect then spread
            hubs=P[:random.randint(1,3)]; c=set([random.choice(hubs)]) if sz else set()
            K,_=know(C,P); key=(lambda x:(len(K[x])+random.random()*3))
            for x in sorted([p for p in P if p not in c],key=key)[:max(0,sz-1)]: c.add(x)
            C.append(list(c))
    return C
def Dg(q,r,J): return sum(r+q*(i//q) for i in range(r+J*q))
f=lambda s,q:(s%q)*(q-s%q)
for it in range(N):
    k=random.randint(2,7); q=k-1
    n=random.randint(k+1,min(6*k,26)); g=-(-(n-1)//q); r=n-1-(g-1)*q; P=list(range(n))
    # Lemma 5, 6, 7 with holes
    m=random.randint(2,2*g+2); C=randsched(n,k,m,random.random()<.4)
    K,at=know(C,P); D=sum(n-len(K[v]) for v in P); qq=[max(len(c)-1,0) for c in C]; B=sum(qq); W=sum(x*(q-x) for x in qq)
    own=[(v,ownpath(C,v)) for v in P]
    if all(not o for v,o in own):
        cnt['L6 tested']+=1; assert 2*D>=2*n*(n-1)-(n+k)*B+W
    # force B=n-1 for lemma 7
    C7=randsched(n,k,m,False); 
    while sum(max(len(c)-1,0) for c in C7)>n-1: 
        c=random.choice([c for c in C7 if c]); c.pop(); 
        if len(c)==1:c.pop()
    while sum(max(len(c)-1,0) for c in C7)<n-1:
        d=n-1-sum(max(len(c)-1,0) for c in C7); C7.append(random.sample(P,min(k,d+1)))
    K7,_=know(C7,P); D7=sum(n-len(K7[v]) for v in P); W7=sum(max(len(c)-1,0)*(q-max(len(c)-1,0)) for c in C7); BB=n-1
    assert 2*D7>=BB*(BB-q)+W7; cnt['L7']+=1; cnt['L7 eq']+=2*D7==BB*(BB-q)+W7
    for v,o in own:
        if o:
            op=random.choice(o); new=remove(C,P,v,op); P2=[p for p in P if p!=v]
            K2,at2=know(new,P2)
            for u in P2: assert K2[u]>=K[u]-{v}
            e=op[3]
            for t in range(len(C)):
                want=len(C[t])-(1 if t in(e[0],e[-1]) else 0); want=0 if want<2 else want
                assert len(new[t])==want and len(set(new[t]))==len(new[t])
            _,r1=reach(C,P);_,r2=reach(new,P2)
            for t in range(len(C)):
                for x in r1[t]:
                    if len(new[t])>=2 and len(new[x])>=2: assert x in r2[t]
            al=sum(v not in K[u] for u in P); be=n-len(K[v]); D2=sum(n-1-len(K2[u]) for u in P2); assert D2<=D-al-be
            B1,_=reach(C,P); assert al==n-len(B1[e[0]]) and be==n-len(at[e[-1]])
            cnt['L5']+=1; cnt['L5 a=1,b=s']+= op[0]==0 and op[1]==len(e)-1; cnt['L5 inner']+= op[0]>0 and op[1]<len(e)-1
    # process of 3.2, J>=1
    Js=[J for J in range(1,g-1)]
    if Js:
        J=random.choice(Js+[1,2] if g>=4 else Js); m=2*g-2-J; b=(J-1)*q+2*r
        C=randsched(n,k,m,True); P2=P[:]; h=0; La=0; s=[0]*m; e_=[0]*m; K,_=know(C,P); D0=sum(n-len(K[v]) for v in P)
        assert D0>=Dg(q,r,J)or(D0==0 and J==1)
        nn=n
        while nn>b+k:
            o=[(v,x) for v in P2 for x in ownpath(C,v)]
            if not o: cnt['proc noho']+=1; break
            v,op=random.choice(o); K,at=know(C,P2); R,_=reach(C,P2); e=op[3]
            La+=(nn-len(R[e[0]]))+(nn-len(at[e[-1]])); s[e[0]]+=1; e_[e[-1]]+=1
            C=remove(C,P2,v,op); P2.remove(v); nn-=1; h+=1
        else: cnt['proc bottom']+=1
        K,_=know(C,P2); D1=sum(nn-len(K[v]) for v in P2); qq=[max(len(c)-1,0) for c in C]; W=sum(x*(q-x) for x in qq)
        assert sum(qq)==q*m-2*h and all(q-qq[t]==s[t]+e_[t] for t in range(m)); de=nn-b-k; assert de>=0
        assert D0>=D1+La and 2*D1>=b*b+q*b+de*(b-q-2)+W
        if b>=q:
            assert W+2*La>=2*f(h,q) and W+2*La>=sum(f(x,q) for x in s)+sum(f(x,q) for x in e_); cnt['L8']+=1; cnt['L8 with s,e>=1']+=any(x and y for x,y in zip(s,e_)); cnt['L8 tight']+=W+2*La==2*f(h,q)
    # sections 4,5
    for J in(0,1):
        if g<J+2: continue
        m=2*g-2-J; C=randsched(n,k,m,True)
        # local descent to make deficits small
        def DD(C): K,_=know(C,P); return sum(n-len(K[v]) for v in P)
        d=DD(C)
        for _ in range(random.choice([0,30,150,400])):
            i=random.randrange(m); c=C[i][:]; o=random.choice([p for p in P if p not in c]) if n>k else None
            c[random.randrange(k)]=o; N2=C[:i]+[c]+C[i+1:]; dd=DD(N2)
            if 0<dd<=d+(random.random()<.05): C,d=N2,dd
        if len(set(sum(C,[])))<n:
            cnt['uncalled']+=1; assert d>=Dg(q,r,J); continue
        if d==0: continue
        assert d>=Dg(q,r,J); cnt['S45 J%d'%J]+=1; cnt['S45 eq J%d'%J]+= d==Dg(q,r,J); cnt['S45 <2Dg']+= d<2*Dg(q,r,J)
        K,at=know(C,P); R,rc=reach(C,P); al=[n-len(R[t]) for t in range(m)]; be=[n-len(at[t]) for t in range(m)]
        Es={t for t in range(m) if al[t]==0}; L={t for t in range(m) if be[t]==0}; A=g-1-len(Es); B=g-1-len(L); mid=set(range(m))-Es-L
        assert not Es&L and A>=J and B>=J and len(mid)==A+B-J
        fi={v:min(t for t in range(m) if v in C[t]) for v in P}; la={v:max(t for t in range(m) if v in C[t]) for v in P}
        anc=[{s_ for s_ in range(m) if t in rc[s_]} for t in range(m)]
        y={};z={}
        for v in P:
            t=la[v]
            if t not in L: y[v]=A-len(anc[t]&mid); assert Es<=anc[t] and be[t]>=r+q*y[v]
            t=fi[v]
            if t not in Es: z[v]=B-len(rc[t]&mid); assert L<=rc[t] and al[t]>=r+q*z[v]
        pairs=[(u,v) for v in P for u in P if u not in K[v]]; assert len(pairs)==d
        for u,v in pairs: assert y[v]+z[u]>=J
        for v in {v for u,v in pairs}:
            Cset=mid-anc[la[v]]; x=y[v]; assert len(Cset)==B-J+x
            for u in P:
                if u not in K[v]: assert fi[u] in Cset or (fi[u] in L and z[u]==B)
            for c in range(-1,B+x+3):
                T=[s_ for s_ in Cset if len(rc[s_]&mid)>=c]
                if T: assert len(T)<=len(Cset)-c+1; cnt['L9 tight']+=len(T)==len(Cset)-c+1
        if J==1:
            hv=[v for v in {v for u,v in pairs} if y[v]>=1]; hs=[u for u in {u for u,v in pairs} if z[u]>=1]; c=len(hv);dd=len(hs)
            for v in hv: assert d>=(r+q*y[v])+(c-1)*(r+q)+dd*(r+q)-c*dd
            cnt['(8)']+=len(hv)
            cnt['caseII']+=any(z[u]<0 for u,v in pairs) or any(y[v]<0 for u,v in pairs)
print(dict(cnt))
