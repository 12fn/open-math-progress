"""Referee's adversarial tests of the general statements. mpmath at 60 digits decides every sign.
Nothing imported from the authors' files. usage: random_tests.py [seed] [scale] [digits]"""
import sys, random, itertools, collections
import mpmath as mp
DPS=int(sys.argv[3]) if len(sys.argv)>3 else 60
mp.mp.dps=DPS
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
scale=float(sys.argv[2]) if len(sys.argv)>2 else 1
R=random.Random(seed); C=collections.Counter(); T=lambda n:max(1,int(n*scale))
m=mp.mpf
def fail(name,*info):
    C['FAIL '+name]+=1
    if C['FAIL '+name]<=3: print('FAIL',name,*info)
def rstream(sizes,p=None):
    lev=[h for h,s in enumerate(sizes) for _ in range(s)]; n=len(lev)
    poss=[(i,j) for i in range(n) for j in range(n) if lev[j]==lev[i]+1]
    p=R.random() if p is None else p
    while True:
        E=[e for e in poss if R.random()<p]
        seen={0}; st=[0]
        while st:
            x=st.pop()
            for a,b in E:
                for s,t in((a,b),(b,a)):
                    if s==x and t not in seen: seen.add(t); st.append(t)
        if len(seen)==n: return lev,E
        p=min(1,p+.05)
def lograte(lo=-3,hi=3): return m(10)**R.uniform(lo,hi)
def Lm(lev,E,d,q,links=(),k=0):
    n=len(lev); A=mp.zeros(n)
    def e(i,j,w): A[j,i]+=w; A[i,i]-=w
    for i,j in E: e(i,j,d+q); e(j,i,d)
    for i,j in links: e(i,j,k)
    return A
def equil(A,r):
    """monotone Newton from above: F concave, start is a super-solution; converges down to the equilibrium"""
    n=A.rows
    # super-solution: large multiple of null vector
    B=A.copy(); 
    for j in range(n): B[n-1,j]=1
    p=mp.lu_solve(B,mp.matrix([0]*(n-1)+[1])); c=1/min(p); x=p*c*m('1.5')
    for _ in range(400):
        F=mp.matrix([sum(A[i,j]*x[j] for j in range(n))+r[i]*x[i]*(1-x[i]) for i in range(n)])
        J=A.copy()
        for i in range(n): J[i,i]+=r[i]*(1-2*x[i])
        dx=mp.lu_solve(J,F); x=x-dx
        if max(abs(dx[i]/x[i]) for i in range(n))<m(10)**(15-mp.mp.dps): break
    else: raise RuntimeError('newton')
    assert min(x)>0
    J=A.copy()
    for i in range(n): J[i,i]+=r[i]*(1-2*x[i])
    v=mp.lu_solve(J.T,mp.matrix([-1]*n)); assert min(v)>0
    return x,v,J
def dM(lev,E,d,q,r,links,k):
    A=Lm(lev,E,d,q,links,k); x,v,J=equil(A,r)
    return sum(x[i]*(v[j]-v[i]) for i,j in links),x,v,J
def nb(E,i): return frozenset(a if b==i else b for a,b in E if i in(a,b))
def shape():
    return [R.randint(1,3) for _ in range(R.randint(2,4))]
eps=m(10)**-30
# --- 1. level bounds (3) and derivative identities (1),(2)
for _ in range(T(150)):
    lev,E=rstream(shape()); H=max(lev); n=len(lev); d,q=lograte(-2,2),lograte(-2,2); a=d+q
    r=[lograte() if R.random()<.8 else m(0) for _ in lev]
    if not any(r): continue
    k=lograte(); pairs=[(i,j) for i in range(n) for j in range(n) if i<j and lev[i]==lev[j]]
    links=[(i,j) for i,j in pairs if R.random()<.5]; links+= [(j,i) for i,j in links]
    x,v,J=equil(Lm(lev,E,d,q,links,k),r)
    for l in range(n):
        lo=(d/a)**(H-lev[l]); hi=(a/d)**lev[l]
        if not(lo*(1-eps)<=x[l]<=hi*(1+eps)): fail('level bounds',lev,E,d,q,r)
    C['level bounds']+=1
    if not pairs: continue
    i,j=R.choice(pairs); 
    for lk in([(i,j)],[(i,j),(j,i)]):
        D,x,v,J=dM(lev,E,d,q,r,lk,k); h=k*m(10)**-15
        X=[equil(Lm(lev,E,d,q,lk,k+s*h),r)[0] for s in(-1,1)]
        fd=(sum(X[1])-sum(X[0]))/(2*h)
        if abs(fd-D)>m(10)**-18*(abs(D)+sum(x)/k): fail('formula (1)',fd,D)
        t=lambda y: y[i] if len(lk)==1 else y[i]-y[j]
        if abs(t(x))<m(10)**-8*x[i]: continue
        g=[]
        for s in(-1,1):
            DD,y,_,_=dM(lev,E,d,q,r,lk,k+s*h); g.append(DD/t(y)**2)
        lhs=(g[1]-g[0])/(2*h); xp=[(b-a_)/(2*h) for a_,b in zip(X[0],X[1])]
        rhs=-2/t(x)**2*sum(v[l]*r[l]*xp[l]**2 for l in range(n))
        # a central difference with step 1e-15*k carries roundoff about 10^(15-dps) times the size of the terms;
        # with zero rates allowed, x' can vanish wherever growth is positive; both sides are then zero and only roundoff is left
        noise=m(10)**(25-mp.mp.dps)*max(v)*sum(x)/t(x)**2/k
        if abs(lhs-rhs)>m(10)**-12*(abs(rhs)+abs(D/t(x)**2)/k)+noise: fail('formula (2)',lhs,rhs)
        if abs(rhs)<=noise: C['formula (2) degenerate, both sides zero to roundoff']+=1; print('degenerate lhs',mp.nstr(lhs,3),'rhs',mp.nstr(rhs,3),'growing patches:',[l for l in range(n) if r[l]>0],'their |x_l-1|:',[mp.nstr(abs(x[l]-1),2) for l in range(n) if r[l]>0],'their |x_l\'|:',[mp.nstr(abs(xp[l]),2) for l in range(n) if r[l]>0])
        C['formulas (1),(2)']+=1
print(dict(C),flush=True)
# --- 2. twins: signs, unique maximum
def twinstream(end):
    while True:
        s=shape(); 
        if s[-1 if end=='bottom' else 0]<2: continue
        lev,E=rstream(s); H=max(lev); L=[i for i,l in enumerate(lev) if l==(H if end=='bottom' else 0)]
        i,j=R.sample(L,2)
        E=[e for e in E if j not in e]+[((a if a!=i else j),(b if b!=i else j)) for a,b in E if i in(a,b)]
        E=sorted(set(E))
        # connectivity
        seen={0}
        for _ in lev: seen|={b for a,b in E if a in seen}|{a for a,b in E if b in seen}
        if len(seen)==len(lev): return lev,E,H,i,j
for _ in range(T(500)):
    lev,E,H,i,j=twinstream('bottom'); d,q=lograte(-2,2),lograte(-2,2)
    r=[lograte() if R.random()<.9 else m(0) for _ in lev]; k=lograte(-4,4)
    r[i]+=lograte(-4,2)
    if r[i]<=r[j]: i,j=j,i
    sup=any(r[l]>0 for l in range(len(lev)) if lev[l]<H)
    D=dM(lev,E,d,q,r,[(i,j),(j,i)],k)[0]
    if (sup and not D<0) or (not sup and abs(D)>eps*10**6): fail('bottom twins symmetric',lev,E,d,q,r,k,D)
    if not dM(lev,E,d,q,r,[(i,j)],0)[0]>0: fail('bottom twins directed fast->slow')
    if not dM(lev,E,d,q,r,[(j,i)],0)[0]<0: fail('bottom twins directed slow->fast')
    C['bottom twins signs']+=1
for _ in range(T(500)):
    lev,E,H,i,j=twinstream('top'); q=lograte(-2,2)
    amax=m(2)**(m(1)/H); al=1+(amax-1)*m(R.choice([R.random(),1-10**R.uniform(-6,-1)])); d=q/(al-1)
    r=[lograte() if R.random()<.9 else m(0) for _ in lev]; k=lograte(-4,4); r[i]+=lograte(-4,2)
    if r[i]<=r[j]: i,j=j,i
    sup=any(r[l]>0 for l in range(len(lev)) if lev[l]>0)
    D=dM(lev,E,d,q,r,[(i,j),(j,i)],k)[0]
    if (sup and not D>0) or (not sup and abs(D)>eps*10**6): fail('top twins symmetric',lev,E,d,q,r,k,D)
    if not dM(lev,E,d,q,r,[(i,j)],0)[0]>0: fail('top twins directed')
    C['top twins signs']+=1
for _ in range(T(120)):
    lev,E,H,i,j=twinstream('bottom'); d,q=lograte(-1,1),lograte(-1,1)
    r=[lograte(-2,2) for _ in lev]; r[i]+=lograte(-2,1)
    if r[i]<=r[j]: i,j=j,i
    s=[]
    for e in range(-24,41):
        D,x,v,_=dM(lev,E,d,q,r,[(i,j)],m(10)**(m(e)/4)); s.append(1 if D>0 else -1)
        if not(x[i]<x[j] and x[j]>1): fail('X<Y,Y>1')
    ch=sum(a!=b for a,b in zip(s,s[1:]))
    if s[-1]>0 or ch>1: fail('unique max',lev,E,d,q,r,s)
    C['unique max sign patterns %d change(s)'%ch]+=1
print(dict(C),flush=True)
# --- 3. necessity in section 4: construct failures with POSITIVE rates for random non-twin pairs, by the paper's recipe
def necess(lev,E,d,q,i,j,top,item):
    if not nb(E,i)-nb(E,j): i,j=j,i
    p=min(nb(E,i)-nb(E,j)); a=d+q; c,b0,g=(d,a,-q) if top else (a,d,q); n=len(lev); A=Lm(lev,E,d,q)
    mi,mj=len(nb(E,i)),len(nb(E,j)); Cp=sum(A[p,l] for l in range(n) if l!=p); Dp=-A[p,p]
    def yV(s):
        y=((s-Dp)+mp.sqrt((s-Dp)**2+4*s*Cp))/(2*s); return y,1/(Dp+s*(2*y-1))
    s=None
    if item==3: s=m(1); y,V=yV(s); rat=1+b0*V/2; want=-1
    else:
        want=-1 if top else 1
        if mi!=mj: f,h=m(mi)/mj,m(1)
        else:
            s=m(1)
            while True:
                y,V=yV(s); f=(mi*g+c*(y-1))/(mj*g); h=1+b0*V
                if f>0 and abs(f/h-1)>m(10)**-12: break
                s*=2
        rat=mp.sqrt(f*h)
    for z in range(1,60):
        e=m(10)**-z; r=[1/e]*n; r[i]=rat/e
        if s is not None: r[p]=s
        lk=[(i,j)] if item==3 else [(i,j),(j,i)]
        if item==3: assert r[i]>r[j]
        D,x,v,_=dM(lev,E,d,q,r,lk,0)
        if D*want>0 and abs(D)>eps*e*e:
            if min(r)<=0 or (top and not x[i]<1) or (not top and not x[i]>1): return None
            return r
    return None
def randpair(top):
    while True:
        lev,E=rstream(shape()); H=max(lev); L=[i for i,l in enumerate(lev) if l==(0 if top else H)]
        if len(L)<2: continue
        i,j=R.sample(L,2)
        if nb(E,i)!=nb(E,j): return lev,E,i,j
for _ in range(T(120)):
  for top in(False,True):
    lev,E,i,j=randpair(top); d,q=lograte(-1,1),lograte(-1,1)
    if R.random()<.5: d,q=m(R.randint(1,5)),m(R.randint(1,5))  # invites the cancellation case
    for item in(2,3):
        if necess(lev,E,d,q,i,j,top,item) is None: fail('necessity',top,item,lev,E,d,q,i,j)
        C['necessity %s item %d'%('top' if top else 'bottom',item)]+=1
print(dict(C),flush=True)
# --- 4. growth criterion
def perron(M):
    """right, left vectors and bound by inverse iteration with a shift kept above the bound"""
    n=M.rows; out=[]
    for A in(M,M.T):
        x=mp.matrix([1]*n); sh=max(sum(A[i,j] for j in range(n)) for i in range(n))+m(10)**-3
        for _ in range(3000):
            y=mp.lu_solve(sh*mp.eye(n)-A,x); y/=max(y)
            w=[sum(A[i,j]*y[j] for j in range(n))/y[i] for i in range(n)]; x=y
            gap=max(w)-min(w)
            if gap<m(10)**(8-mp.mp.dps)*(1+abs(sh)): break
            sh=max(w)+gap/2+m(10)**(6-mp.mp.dps)
        else: raise RuntimeError('perron')
        out.append(x)
    return out[0],out[1],max(w)
def drho(lev,E,d,q,r,links,k):
    M=Lm(lev,E,d,q,links,k)
    for i in range(len(r)): M[i,i]+=r[i]
    x,y,rho=perron(M); return sum(x[i]*(y[j]-y[i]) for i,j in links)/(y.T*x)[0],rho
def redsym(lev,E,d,q,r,S):
    Tt=[i for i in range(len(lev)) if i not in S]; w=mp.sqrt(d*(d+q)); L=Lm(lev,E,d,q)
    ok=True
    for z in(m(137),m(1009)/3,m(5000)/7,m(911),m(20011),m(88),m(301)):
        z+=max(r)+4*(d+d+q)*len(lev)
        B=mp.zeros(len(Tt))
        for a,s in enumerate(Tt):
            for b,t in enumerate(Tt):
                if s==t: B[a,b]=z-L[s,s]-r[s]
                elif L[s,t]!=0: B[a,b]=-w
        U=mp.matrix(len(S),len(Tt))
        for a,s in enumerate(S):
            for b,t in enumerate(Tt): U[a,b]=w if L[s,t]!=0 else 0
        M=U*mp.lu_solve(B,U.T[:,0]) if False else U*(B**-1)*U.T
        for a,s in enumerate(S): M[a,a]+=L[s,s]
        dg=[M[a,a] for a in range(len(S))]; of=[M[a,b] for a in range(len(S)) for b in range(len(S)) if a!=b]
        tol=m(10)**-35*z
        if max(dg)-min(dg)>tol or max(of)-min(of)>tol: ok=False
    return ok
def necessity_growth(lev,E,d,q,r,S):
    """search single edges with small k=0 derivative >0 and r_i>r_j on S, rates >=0 on S"""
    for t in range(4000):
        rr=list(r); base=lograte(-1,3)
        for s in S: rr[s]=base+ (d+q)*len(lev)*m(R.uniform(0,2)) if t%2 else lograte(-2,3)
        i,j=R.sample(S,2)
        if rr[i]<rr[j]: i,j=j,i
        if t%3: rr[i]=rr[j]+(d+q)*m(10)**R.uniform(-5,0)
        if drho(lev,E,d,q,rr,[(i,j)],0)[0]>eps: return rr,i,j
    return None
mp.mp.dps=50
for _ in range(T(160)):
    # half of the time force symmetric reduction by taking all of a twin class / complete join
    lev,E=rstream([R.randint(1,3) for _ in range(R.randint(2,3))],p=R.choice([None,1])); n=len(lev); d,q=lograte(-1,1),lograte(-1,1)
    if R.random()<.5: d,q=m(R.randint(1,4)),m(R.randint(1,4))
    c=[h for h in set(lev) if lev.count(h)>=2]
    if not c: continue
    h=R.choice(c); L=[i for i in range(n) if lev[i]==h]; S=R.sample(L,R.randint(2,len(L)))
    r=[m(R.choice([0,1,1,2,5])) for _ in lev]
    if redsym(lev,E,d,q,r,S):
        for _ in range(12):
            rr=list(r); order=R.sample(S,R.randint(2,len(S)))
            vals=sorted([lograte(-3,3) for _ in S],reverse=True)
            if R.random()<.4: b=lograte(-2,2); vals=[b*(1+m(10)**-3*(len(S)-t)) for t in range(len(S))]
            for s,vv in zip(order+[s for s in S if s not in order],vals): rr[s]=vv
            lk=list(zip(order,order[1:])); k=R.choice([m(0),lograte(-3,3)])
            D,_=drho(lev,E,d,q,rr,lk,k)
            if not D<0: fail('growth sufficiency',lev,E,d,q,rr,lk,k,D)
            C['growth sufficiency strings']+=1
    else:
        if necessity_growth(lev,E,d,q,r,S) is None: fail('growth necessity',lev,E,d,q,r,S)
        C['growth necessity sets']+=1
print(dict(C),flush=True)
# --- 5. the fourteen table rows, authors' box and a wider one
mp.mp.dps=50
Gs={'G.1':([3,1],None,[1,2,3],()),'G.2':([1,3],None,[2,3,4],()),'G.3':([1,2,2],[(1,2),(1,3),(2,4),(3,5)],[4,5],(2,3)),
 'G.4':([2,2,1],[(1,3),(2,4),(3,5),(4,5)],[1,2],(3,4)),'G.5':([2,1,2],None,[1,2],()),'G.6':([2,1,2],None,[4,5],())}
Bs={'B.1':([1,1,2],[(3,4),(4,3)],-1,0,0),'B.2':([2,1,2],[(4,5),(5,4)],-1,0,0),'B.3':([2,1,1],[(1,2),(2,1)],1,0,1),'B.4':([2,1,2],[(1,2),(2,1)],1,0,1),
 'B.5':([1,1,2],[(3,4)],1,1,0),'B.6':([2,1,1],[(1,2)],1,1,1),'B.7':([1,1,2],[(3,4)],-1,-1,0),'B.8':([2,1,1],[(1,2)],-1,-1,1)}
full=lambda sz:([h for h,s in enumerate(sz) for _ in range(s)])
def alledges(lev): return [(i,j) for i in range(len(lev)) for j in range(len(lev)) if lev[j]==lev[i]+1]
for it in range(T(120)):
    wide=it%2; samp=(lambda:lograte(-3,3)) if wide else (lambda:m(R.uniform(0,10)))
    for nme,(sz,E,st,tie) in Gs.items():
        lev=full(sz); EE=alledges(lev) if E is None else [(a-1,b-1) for a,b in E]
        r=[samp() for _ in lev]
        if tie: r[tie[1]-1]=r[tie[0]-1]
        for s,vv in zip(st,sorted([r[s-1] for s in st],reverse=True)): r[s-1]=vv
        d,q=samp(),samp(); lk=[(a-1,b-1) for a,b in zip(st,st[1:])]
        if not drho(lev,EE,d,q,r,lk,R.choice([m(0),samp()]))[0]<0: fail(nme,d,q,r)
        C[nme]+=1
    for nme,(sz,lk,sg,order,drift) in Bs.items():
        lev=full(sz); EE=alledges(lev); lk=[(a-1,b-1) for a,b in lk]; r=[samp() for _ in lev]; d,q=samp(),samp()
        if drift: d=q/(mp.sqrt(2)-1)*(1+m(10)**R.uniform(-6,1))
        i,j=lk[0]
        if order and (r[i]-r[j])*order<0: r[i],r[j]=r[j],r[i]
        D=dM(lev,EE,d,q,r,lk,0 if order else R.choice([m(0),samp()]))[0]
        if not D*sg>0: fail(nme,d,q,r,D)
        C[nme]+=1
for a,b in sorted(C.items()): print(a,b)
print('ANY FAIL' if any(c.startswith('FAIL') for c in C) else 'NO FAILURES')
