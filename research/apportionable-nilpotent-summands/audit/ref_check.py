"""Referee's own implementation, written from PROOF.md text only. Exact arithmetic in Q(zeta_12)."""
import random, sys, time, itertools
from fractions import Fraction as F
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
# element = 4-tuple in basis 1,z,z^2,z^3; z^4 = z^2-1
def mul(a,b):
    c=[0]*7
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: c[i+j]+=x*y
    for k in (6,5,4):
        c[k-2]+=c[k]; c[k-4]-=c[k]
    return tuple(c[:4])
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
Z0=(0,0,0,0); ONE=(1,0,0,0)
ZT=[ONE]
for _ in range(11): ZT.append(mul(ZT[-1],(0,1,0,0)))
def galois(a,g):
    r=Z0
    for i,x in enumerate(a):
        if x: r=add(r,tuple(x*y for y in ZT[(g*i)%12]))
    return r
def conj(a): return galois(a,11)
def inv(a):
    c=mul(mul(galois(a,5),galois(a,7)),galois(a,11))
    n=mul(a,c); assert n[1:]==(0,0,0) and n[0]!=0
    return tuple(F(x)/n[0] for x in c)
def scal(q): return (F(q),0,0,0)
W=ZT[2]; Wb=ZT[10]
assert add(W,Wb)==ONE and mul(W,Wb)==ONE
def mm(A,B):
    Bt=list(zip(*B)); R=[]
    for r in A:
        row=[]
        for c in Bt:
            s=Z0
            for x,y in zip(r,c):
                if x!=Z0 and y!=Z0: s=add(s,mul(x,y))
            row.append(s)
        R.append(row)
    return R
def rank(A):
    A=[list(r) for r in A]; r=0
    for c in range(len(A[0])):
        p=next((i for i in range(r,len(A)) if A[i][c]!=Z0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; iv=inv(A[r][c]); A[r]=[mul(iv,x) if x!=Z0 else x for x in A[r]]
        for i in range(r+1,len(A)):
            f=A[i][c]
            if f!=Z0: A[i]=[sub(x,mul(f,y)) if y!=Z0 else x for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A): break
    return r
def ranks(M,kmax):
    out=[len(M)]; P=M
    for k in range(kmax):
        if out[-1]==0: out.append(0); continue
        out.append(rank(P)); P=mm(P,M)
    return out
def charpoly(M): # Faddeev-LeVerrier
    n=len(M); c=[ONE]; K=[[Z0]*n for _ in range(n)]
    for k in range(1,n+1):
        for i in range(n): K[i][i]=add(K[i][i],c[-1])
        K=mm(M,K); t=Z0
        for i in range(n): t=add(t,K[i][i])
        c.append(mul(t,scal(F(-1,k))))
    return c
def shift(M,l): return [[sub(x,l) if i==j else x for j,x in enumerate(r)] for i,r in enumerate(M)]
def uniform(M):
    k=mul(M[0][0],conj(M[0][0]))
    return all(mul(x,conj(x))==k for r in M for x in r),k
# ---- the construction ----
def outer(x,v): return [[mul(a,b) for b in v] for a in x]
def Hmat(v,t,y): # y[2..q-1]
    q=len(v); H=[list(v) for _ in range(q)]
    for i in range(1,q-1):
        c=sub(t,v[i-1])
        for a in range(q):
            if y[i+1][a]: H[a][i-1]=add(H[a][i-1],c); H[a][i]=sub(H[a][i],c)
    return H
def splitUBV(B,rows):
    return [[mul(b,p) for b,v in zip(r,rows) for p in v] for r,vi in zip(B,rows) for _ in vi]
def sec5(q,eps):
    v=[ONE if i%2==0 else neg(ONE) for i in range(q-2)]; s=(q-2)%2
    v+= {1:[W,Wb],0:[W,neg(W)],-1:[neg(W),neg(Wb)]}[eps-s]
    y={i:[1 if a<i else 0 for a in range(q)] for i in range(1,q)}
    return Hmat(v,v[q-2],y)
def step(B,m):
    n=len(B); one=[ONE]
    if all(x==Z0 for r in B for x in r):
        if m==1: return [[Z0]*(n+1) for _ in range(n+1)]
        C=sec5(m,0)
        for _ in range(n): C=step(C,1)
        return C
    if m==1: return splitUBV(B,[[W,Wb]]+[one]*(n-1))
    if m%2==1 and n==1:
        return [[mul(B[0][0],x) for x in r] for r in sec5(m+1,1)]
    r=m if m%2==0 else m-1; q=r+1
    v=[ONE if i%2==0 else neg(ONE) for i in range(q)]
    x={i:[int((a<=i) if i%2==0 else (a>i)) for a in range(1,q+1)] for i in range(1,r+1)}
    rows=[v]+[one]*(n-1)
    if m%2: rows[1]=[W,Wb]
    M=splitUBV(B,rows); H=Hmat(v,W,x)
    for a in range(q):
        for b in range(q): M[a][b]=mul(B[0][0],H[a][b])
    if m%2:
        for a in range(q):
            if x[1][a]: M[a][q],M[a][q+1]=M[a][q+1],M[a][q]
    return M
def verify(B,m,M,lams=(),cp=True):
    n=len(B); assert len(M)==n+m and all(len(r)==n+m for r in M)
    u,k=uniform(M); assert u,"nonuniform"
    if any(x!=Z0 for r in B for x in r): assert k==uniform(B)[1],"modulus"
    K=n+m+1
    rb,rm=ranks(B,K),ranks(M,K)
    assert rm==[rb[j]+max(m-j,0) for j in range(K+1)],("ranks",rb,rm)
    if cp: assert charpoly(M)==charpoly(B)+[Z0]*m,"charpoly"
    for l in lams:
        a,b=ranks(shift(B,l),n+1),ranks(shift(M,l),n+1)
        assert [n-x for x in a]==[n+m-x for x in b],"lambda structure"
# ---- inputs ----
PY=[mul(add(scal(F(a,c)),mul(ZT[3],scal(F(b,c)))),ONE) for a,b,c in ((3,4,5),(4,-3,5),(5,12,13),(-8,15,17))]
def rnd(n,mode):
    kap=scal(random.choice([1,1,2,F(3,2)]))
    if mode=='mu12': f=lambda:ZT[random.randrange(12)]
    elif mode=='pm1': f=lambda:ZT[6*random.randrange(2)]
    elif mode=='mu4': f=lambda:ZT[3*random.randrange(4)]
    elif mode=='mu3': f=lambda:ZT[4*random.randrange(3)]
    else: f=lambda:mul(ZT[random.randrange(12)],random.choice(PY+[ONE]))
    if mode=='rank1':
        a=[f() for _ in range(n)]; b=[f() for _ in range(n)]; B=outer(a,b)
    else: B=[[f() for _ in range(n)] for _ in range(n)]
    if n>1 and random.random()<.3: B[1]=list(B[0])
    if n>1 and random.random()<.15:
        for r in B: r[1]=neg(r[0])
    return [[mul(kap,x) for x in r] for r in B]
def main():
    t=time.process_time(); cnt={}
    def tick(k): cnt[k]=cnt.get(k,0)+1
    # sec 2: all activity patterns, both options for v_{q-1}
    for q in range(2,11):
        for opt in (0,1):
            for tt in (W,Wb,neg(W),neg(Wb),PY[0],PY[2]):
                v=[ONE if i%2==0 else neg(ONE) for i in range(q-2)]+[tt if opt else (ONE if q%2==0 else neg(ONE)),PY[3]]
                for pat in itertools.product((0,1),repeat=q-2):
                    row=list(v)
                    for i,a in enumerate(pat):
                        if a: c=sub(tt,v[i]); row[i]=add(row[i],c); row[i+1]=sub(row[i+1],c)
                    assert all(mul(x,conj(x))==ONE for x in row); tick('sec2 rows')
    # A order 1, A=0
    for b in (ONE,W,scal(F(3,2)),mul(PY[0],ZT[1])):
        for m in range(1,10): B=[[b]]; verify(B,m,step(B,m),[b]); tick('order one')
    for n in range(1,4):
        for m in range(1,9): B=[[Z0]*n for _ in range(n)]; verify(B,m,step(B,m)); tick('zero')
    for n in range(2,6):
        for m in range(1,9):
            for mode in ('pm1','mu4','mu3','mu12','rank1','pyth'):
                if mode=='pyth' and n*m>16: continue
                B=rnd(n,mode); rb=ranks(B,n+1)
                kind='nonsing' if rb[1]==n else 'sing, zero semisimple' if rb[2]==rb[1] else 'sing, zero defective'
                verify(B,m,step(B,m),cp=n+m<=9); tick('random '+kind)
    # defective at nonzero eigenvalue (roots of unity times small ints, searched)
    found=0; tries=0
    while found<25 and tries<60000:
        tries+=1; n=random.choice((3,3,4)); B=rnd(n,random.choice(('pm1','mu4','mu3','mu12')))
        for l in (ONE,neg(ONE),scal(2),scal(-2),W,ZT[3],scal(-1),ZT[4]):
            S=shift(B,l); r1=rank(S)
            if r1<n and rank(mm(S,S))<r1:
                m=random.randrange(1,7); verify(B,m,step(B,m),[l]); found+=1; tick('defective at nonzero eigenvalue'); break
    # iteration; total blocks compared by ranks
    for _ in range(40):
        n=random.randrange(1,4); mode=random.choice(('zero','pm1','mu12','rank1')) 
        B=[[Z0]*n for _ in range(n)] if mode=='zero' else rnd(n,mode)
        ms=[random.randrange(1,5) for _ in range(random.randrange(2,5))]; M=B
        for m in ms: M=step(M,m)
        N=len(M); rb=ranks(B,N+1); rm=ranks(M,N+1)
        assert uniform(M)[0] and rm==[rb[j]+sum(max(m-j,0) for m in ms) for j in range(N+2)]
        if mode!='zero': assert uniform(M)[1]==uniform(B)[1]
        tick('iterated '+('zero' if mode=='zero' else 'nonzero'))
    # negative controls: the checker must object
    B=rnd(3,'mu12'); caught=0
    M=step(B,5); M[2][3]=neg(M[2][3])
    try: verify(B,5,M)
    except AssertionError: caught+=1
    M=step(B,5)
    for a in range(1,5): M[a][5],M[a][6]=M[a][6],M[a][5]   # undo swap: loses link h->x1
    try: verify(B,5,M)
    except AssertionError as e: caught+=1
    try: verify(B,4,splitUBV(B,[[ONE,neg(ONE),ONE,neg(ONE),ONE],[ONE],[ONE]]))
    except AssertionError: caught+=1
    assert caught==3; cnt['negative controls caught']=caught
    for k,v in sorted(cnt.items()): print(f'{k}: {v}')
    print('ALL PASS, cpu s',round(time.process_time()-t,1))
if __name__=='__main__': main()
