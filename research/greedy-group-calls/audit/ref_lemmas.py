# Written by the second AI referee, in a separate session on another machine, before that session opened our programs. Published unchanged apart from this header.
# Usage: ref_lemmas.py SEED (runs about 100 s; do not use python -O)
# Referee's tests of Lemma 5 (removal), Lemma 6, 7, 8, inequality (2) and Theorem 1 as statements. Random schedules, seeds fixed.
import random,sys,time
PLANT=sys.argv[2] if len(sys.argv)>2 else ''
rnd=random.Random(int(sys.argv[1])); T0=time.time(); LIM=100
def know(P,S):
    K={p:1<<p for p in P}
    for c in S:
        if len(c)<2: continue
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
    return K
def reach(S,t):               # people reached from call t; calls (size>=2) reached
    R=set(S[t]);C={t}
    for i in range(t+1,len(S)):
        if len(S[i])>=2 and R&S[i]: R|=S[i];C.add(i)
    return R,C
def hear(S,v,order):          # list of (a,b,chain) ; chain = [(call, holder leaving this call)...] ending at b with last carrier
    ev=[t for t in range(len(S)) if v in S[t] and len(S[t])>=2]
    for a in order(ev):
        par={u:[(a,u)] for u in S[a] if u!=v}
        outs=[]
        for t in range(a+1,len(S)):
            c=S[t]
            if len(c)<2: continue
            inn=[u for u in c if u in par]
            if inn and v in c: outs.append((t,par[rnd.choice(inn)]))
            if inn:
                for u in c:
                    if u!=v and u not in par: par[u]=par[rnd.choice(inn)]+[(t,u)]
        if outs: b,ch=rnd.choice(outs);return ev,a,b,ch
    return None
def remove(P,S,v,h):          # exactly as in the text of Lemma 5
    ev,a,b,ch=h; A=ev.index(a);B=ev.index(b); s=len(ev); new=[set(c) for c in S]
    others=[p for p in P if p!=v]
    def put(t,sub):
        c=new[t]
        if sub not in c: c.add(sub)
        else: c.add(rnd.choice([p for p in others if p not in c]))
    for t in ev:new[t].discard(v)
    def holder(t):
        x=None
        for (tt,u) in ch:
            if tt<=t:x=u          # holder just after t
        return x
    for i in range(1,A+1): put(ev[i], rnd.choice([p for p in S[ev[i-1]] if p!=v] if PLANT!='sub' else others))
    for i in range(A+1,B): put(ev[i], holder(ev[i]) if PLANT!='holder' else rnd.choice(others))
    for i in range(s-2,B-1,-1): put(ev[i], rnd.choice([p for p in S[ev[i+1]] if p!=v]))
    return new,ev[0],ev[-1]
def rand_sched(n,k,m,sizes=None):
    mode=rnd.random(); S=[]; P=list(range(n)); called=set()
    for t in range(m):
        z=sizes[t] if sizes else k
        if z<2: S.append(set());continue
        if mode<.25: c=set(rnd.sample(P,z))
        elif mode<.6 and S and called:         # gather with few old people, then mix
            old=rnd.choice([1,1,1,2]); c=set(rnd.sample(sorted(called),min(old,len(called))))
            un=[p for p in P if p not in called]; rnd.shuffle(un)
            for p in un[:z-len(c)]:c.add(p)
            K=know(P,S); rest=sorted((p for p in P if p not in c),key=lambda p:(bin(K[p]).count('1'),rnd.random()))
            for p in rest[:z-len(c)]:c.add(p)
        elif mode<.9 and S:                        # greedy with noise
            K=know(P,S);w=sorted(P,key=lambda p:(bin(K[p]).count('1')+rnd.choice([0,0,0,1,3]),rnd.random())); c={w[-1]}
            for p in w:
                if len(c)<z:c.add(p)
        else: c=set(rnd.sample(P,z))
        S.append(c);called|=c
    if mode<.8 and rnd.random()<.4:   # time reversal
        S=S[::-1]
    return S
f=lambda x,q:(x%q)*(q-x%q)
cnt=dict(l5=0,l5path=0,l6=0,l7=0,l8=0,l8eq=0,proc=0,thm1=0,thm1eq=0,case4=0,both=0)
def deficit(P,S):
    K=know(P,S);return sum(len(P)-bin(K[p]).count('1') for p in P)
while time.time()-T0<LIM:
    q=rnd.randint(1,6);k=q+1;g=rnd.randint(2,9);r=rnd.randint(1,q);n=1+(g-1)*q+r
    if n>40 or n<=k: continue
    J=rnd.randint(1,max(1,g-2)); m=2*g-2-J
    if m<g: continue
    # Lemma 7: sizes with B=n-1
    if rnd.random()<.2:
        B=n-1;qs=[]
        while B>0:x=rnd.randint(1,min(q,B));qs.append(x);B-=x
        S=rand_sched(n,k,len(qs),[x+1 for x in qs]);D=deficit(range(n),S);W=sum(x*(q-x) for x in qs);B=n-1
        assert 2*D>=B*(B-q)+W;cnt['l7']+=1
    S=rand_sched(n,k,m);P=list(range(n));D0=D=deficit(P,S);Dg=r*r+2*r*q*J+q*q*J*(J-1)//2;b=(J-1)*q+2*r
    if J>=2:
        assert D>=Dg,(n,k,m,S);cnt['thm1']+=1;cnt['thm1eq']+=D==Dg
    st=[0]*m;en=[0]*m;Lam=0;h=0;hears=True
    while len(P)>b+k:
        cand=P[:];rnd.shuffle(cand);hh=None
        for v in cand:
            hh=hear(S,v,lambda ev:rnd.sample(ev,len(ev)))
            if hh:break
        if not hh:hears=False;break
        K=know(P,S);N,x,y=remove(P,S,v,hh)
        al=len(P)-len(reach(S,x)[0]);be=len(P)-bin(K[v]).count('1')
        assert be==len(P)-max(bin(K[p]).count('1') for p in [v]) and al==sum(1 for p in P if not K[p]>>v&1)
        P2=[p for p in P if p!=v];K2=know(P2,N)
        for p in P2: assert (K[p]&~(1<<v))&~K2[p]==0,'Lemma 5 knowledge'
        for t in range(m):
            zo=len(S[t]) if len(S[t])>=2 else 0;zn=len(N[t]);assert zn==zo-(t in(x,y)) or zo==0,(zo,zn)
        N=[c if len(c)>=2 else set() for c in N]
        for t in range(m):
            if len(N[t])>=2:
                R1,C1=reach(S,t);R2,C2=reach(N,t)
                assert all(u in C2 for u in C1 if len(N[u])>=2),'Lemma 5 paths'
                assert R1-{v}<=R2,'reached people';cnt['l5path']+=1
        st[x]+=1;en[y]+=1;Lam+=al+be;h+=1;S=N;P=P2;cnt['l5']+=1
        D2=deficit(P,S);assert D2<=D-al-be;D=D2
    qs=[max(len(c)-1,0) for c in S];W=sum(x*(q-x) for x in qs);B=sum(qs);nn=len(P);de=nn-b-k
    assert B==q*m-2*h and all(q-qs[t]==st[t]+en[t] for t in range(m))
    if not hears: assert 2*D>=2*nn*(nn-1)-(nn+k)*B+W;cnt['l6']+=1
    else: assert B==nn-1
    assert 2*D>=b*b+q*b+de*(b-q-2)+W;cnt['proc']+=1
    if b>=q:
        assert W+2*Lam>=2*f(h,q),'Lemma 8';cnt['l8']+=1;cnt['l8eq']+=W+2*Lam==2*f(h,q)
        for t in range(m):cnt['both']+=st[t]>0 and en[t]>0
    if J==2 and r<q and (r+de)%q==0 and de>0:cnt['case4']+=1
print('no failure',cnt)
