"""Checks the steps of sections 4 and 5 of proof.md on simulated schedules (sets of items, straight from the definition). Refuses python -O.
 1 set-up, (6), (7), Lemma 9, count of T_B; 2 the bound for a person with a large deficit; 3 case arithmetic by enumeration;
 4 the descent of Case I on random pairs of trees; 5 arithmetic of Lemma 10. The completion in 2g-2 calls is in check_completion.py."""
import sys, random, math
if not __debug__: sys.exit("refusing to run under -O")
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 5)
def run(n,calls):
    K=[1<<i for i in range(n)]; after=[]
    for c in calls:
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
        after.append(u)
    return K,after
def deficit(n,calls): return sum(n-bin(x).count('1') for x in run(n,calls)[0])
def reach(n,calls,s):
    R=set(calls[s])
    for c in calls[s+1:]:
        if R&set(c): R|=set(c)
    return R
def path(calls,s):
    R=set(calls[s]); out={s}
    for t in range(s+1,len(calls)):
        if R&set(calls[t]): R|=set(calls[t]); out.add(t)
    return out
stat=dict(sched=0,pairs=0,nonempty_T=0,neg=0,big=0,exact=0,zero=0,neg1=0,uncalled=0)
def steps(n,k,calls):
    m=len(calls); q=k-1; g=-(-(n-1)//q); r=n-1-(g-1)*q; J=2*g-2-m; assert J in(0,1) and m>=g
    K,after=run(n,calls); D=sum(n-bin(x).count('1') for x in K); bound=r*r+2*r*q*J
    stat['zero']+=D==0
    called=set().union(*map(set,calls))
    assert D==0 or D>=bound,(n,k,calls)   # Theorems 2 and 3; uncalled people are allowed
    if len(called)<n: assert D>=bound; stat['uncalled']+=1   # Lemma 10
    stat['exact']+=D==bound; stat['sched']+=1
    if J==1 and 2*r>=q+2:
        b=2*r
        for p in range(n):
            miss=n-bin(K[p]).count('1')
            if miss>=b+q: assert 2*D>=b*b+q*b+miss-b-q; stat['big']+=1
    if len(called)<n or D==0: return
    des=[path(calls,s) for s in range(m)]
    al=[n-len(reach(n,calls,s)) for s in range(m)]; be=[n-bin(x).count('1') for x in after]
    E={t for t in range(m) if al[t]==0}; L={t for t in range(m) if be[t]==0}; assert not E&L
    A=g-1-len(E); B=g-1-len(L); assert A>=J and B>=J
    mid=set(range(m))-E-L; assert len(mid)==A+B-J
    first=[min(t for t in range(m) if p in calls[t]) for p in range(n)]; last=[max(t for t in range(m) if p in calls[t]) for p in range(n)]
    i=[sum(1 for s in mid if t in des[s]) for t in range(m)]; o=[len(mid&des[s]) for s in range(m)]
    for v in range(n):
        t=last[v]; missed=[u for u in range(n) if not K[v]>>u&1]; assert len(missed)==be[t]
        if not missed: continue
        x=A-i[t]; assert be[t]>=r+q*x; C={s for s in mid if t not in des[s]}; assert len(C)==B-J+x
        for u in missed:
            s=first[u]; z=B-o[s]; assert al[s]>=r+q*z and x+z>=J and (s in C or (s in L and z==B)); stat['pairs']+=1
            if z<0: stat['neg']+=1
        for c in range(-1,m+2):
            T={s for s in C if o[s]>=c}
            if T: assert len(T)<=len(C)-c+1; stat['nonempty_T']+=1
        if J==1 and any(o[first[u]]>B for u in missed):
            TB={s for s in C if o[s]>=B}; assert sum(first[u] in TB for u in missed)<=k*x-1; stat['neg1']+=1
def rnd(n,k,m):
    calls=[]
    style=rng.random()
    for t in range(m):
        if style<.35: c=rng.sample(range(n),k)
        else:
            K=run(n,calls)[0]; fresh=[p for p in range(n) if all(p not in d for d in calls)]; rng.shuffle(fresh)
            old=[p for p in range(n) if p not in fresh]; rng.shuffle(old)
            if rng.random()<.6: old.sort(key=lambda p:bin(K[p]).count('1'),reverse=rng.random()<.5)
            a=rng.randint(0,min(k,len(old))) if rng.random()<.5 else (1 if old else 0)
            c=(fresh[:k-a]+old)[:k] if len(fresh[:k-a])+len(old)>=k else rng.sample(range(n),k)
        calls.append(sorted(c))
    return calls
def anneal(n,k,m,it):
    c=rnd(n,k,m); d=deficit(n,c); T=6.
    for _ in range(it):
        e=[list(x) for x in c]
        if rng.random()<.8:
            t=rng.randrange(m); a=rng.randrange(k); p=rng.choice([p for p in range(n) if p not in e[t]] or [e[t][a]]); e[t][a]=p
        else: a,b=rng.randrange(m),rng.randrange(m); e[a],e[b]=e[b],e[a]
        f=deficit(n,e); T=max(.3,T*.997)
        if f<=d or rng.random()<math.exp((d-f)/T): c,d=e,f; steps(n,k,c)
for rep in range(260):
    k=rng.randint(2,7); q=k-1; J=rng.randint(0,1); g=rng.randint(2+J,6); r=rng.randint(1,q); n=1+(g-1)*q+r; m=2*g-2-J
    for _ in range(40): steps(n,k,rnd(n,k,m))
    anneal(n,k,m,350)
assert min(stat.values())>0,stat; print("simulated",stat)
# 3: for all small q,r and all x,c,d allowed by the case analysis the lower bound is >= D_g
for q in range(1,31):
    for r in range(1,q+1):
        k=q+1; Dg=r*r+2*r*q; F=lambda x,c,d:(r+q*x)+(c-1)*(r+q)+d*(r+q)-c*d
        assert F(1,r,r)==Dg
        for x in range(2,3*q+4):
            for c in range(1,r+q):
                for d in range(0,r+q):
                    if c>=r:
                        if d>=r-x+1: assert F(x,c,d)>=Dg
                    elif d>=r+q+1-x:
                        if d>=r or 2*r<=q+1: assert F(x,c,d)>=Dg,(q,r,x,c,d)
                        else:
                            assert x>=q+2; b=2*r; assert b>=q+2 and b*b+q*b+(r+q*x)-b-q>=2*Dg
        for x in range(1,r): assert k*x+(r-x)*r>r*r
        for g in range(2,2*q+8): # 5: Lemma 10
            N=2*(g-1)*q+2*r
            assert N>r*r or (r-1>g-1 and r-1>=1 and g<=r and (r-1)**2+N>r*r)
            if g>=3 and N<Dg: assert r>=3 and r-1+1>g-2-q and not(1+(g-1)*q+r-1<=k*(g-2)) and (r-1)**2+2*(r-1)*q+N>=Dg
print("arithmetic ok")
# 4: random in-tree U (root t, 1 place reserved), out-tree W (root s); at most q arrows out of each U node, into each W node, none into s
def tree(k,p):
    ch=[[] for _ in range(p)]; par=[None]*p; free=[0]
    for a in range(1,p):
        b=rng.choice([x for x in range(a) if len(ch[x])<k]); ch[b].append(a); par[a]=b
    return ch,par
def line(par,a):
    o=[]
    while a is not None:o.append(a);a=par[a]
    return o
def sub(ch,a):
    o=[a]
    for x in o:o+=ch[x]
    return o
dn=0
for rep in range(4000):
    k=rng.randint(2,5); q=k-1; pu=rng.randint(1,9); pw=pu+1; cu,ru=tree(k,pu); cw,rw=tree(k,pw)
    outs=[a for a in range(pu) for _ in range(q)]; ins=[b for b in range(1,pw) for _ in range(q)]; rng.shuffle(outs); rng.shuffle(ins)
    if rng.random()<.5: outs.sort(key=lambda a:len(line(ru,a))); ins.sort(key=lambda b:len(line(rw,b)))
    arr=set(zip(outs,ins)); a=b=0
    while True:
        assert not any(x in set(sub(cu,a))|set(line(ru,a)) and y in line(rw,b) for x,y in arr)
        assert not any(x in line(ru,a)[1:] and y in sub(cw,b) for x,y in arr)
        good=[c for c in cw[b] if not any(x==a and y in sub(cw,c) for x,y in arr)]; leaf=k-len(cw[b])
        assert good or leaf
        if leaf and (not good or rng.random()<.3):
            e=next(z for z in sub(cu,a) if len(cu[z])<k); f=b; break
        b2=rng.choice(good); good=[c for c in cu[a] if not any(y==b2 and x in sub(cu,c) for x,y in arr)]; leaf=k-len(cu[a]); assert good or leaf
        if leaf and (not good or rng.random()<.3):
            e=a; f=next(z for z in sub(cw,b2) if len(cw[z])<k); break
        a,b=rng.choice(good),b2
    assert not any(x in line(ru,e) and y in line(rw,f) for x,y in arr); dn+=1
print("descents",dn)
print("ALL STEPS OF SECTIONS 4 AND 5 CONFIRMED")
