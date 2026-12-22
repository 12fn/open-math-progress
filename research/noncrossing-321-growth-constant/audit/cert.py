# Referee's own certificate. theta=21/10, N, H differ from the authors'; C columns come from the
# polynomial 3-term recurrence of the rational function W in high-precision interval arithmetic.
import sys,time
from fractions import Fraction as Fr
N=int(sys.argv[1]); H=int(sys.argv[2]); DEL=int(sys.argv[3])  # delta=10^-DEL
th=Fr(21,10); PB=int(__import__("os").environ.get("PB","4500")); ONE=1<<PB; S=10**80
def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)
def I(x): x=Fr(x)*ONE; return (fl(x),ce(x))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[1],a[1]-b[0])
def mul(a,b):
    p=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]); return (min(p)>>PB,-((-max(p))>>PB))
def divpos(a,b):   # b>0
    assert b[0]>0
    lo=min((a[0]*ONE)//b[0],(a[0]*ONE)//b[1]); hi=max(-((-a[1]*ONE)//b[0]),-((-a[1]*ONE)//b[1])); return lo,hi
Z0=(0,0)
def W(x,y):
    q=1-x/(1-y)-y/(1-x); assert 0<x<1 and 0<y<1 and q>0; return 1/q
def section(z):
    zi=I(z); th_i=I(th)
    # polynomials in tau (deg 2): LHS*W_b = P1*W_{b-1}-P2*W_{b-2}+num
    L=[(1-z)**2,-2+2*z,Fr(1)]
    P2=[Fr(1),Fr(-2),Fr(1)]
    P1=[2-z,-4+z,Fr(2)]
    num=[1-z,-2+z,Fr(1)]
    Li=[I(c) for c in L];P2i=[I(c) for c in P2];P1i=[I(c) for c in P1];ni=[I(c) for c in num]
    invL0=divpos(I(1),Li[0])
    y1=z/(1-1/th)
    tot=[]  # sum over j of w_bj y1^j
    prev2=None;prev=None;rows=[];
    tl=I((1-y1)**2);t1=I(2-y1);tn=I(1-y1)
    tp=tp2=None
    for b in range(H):
        cur=[]
        for d in range(N):
            r=Z0
            for e in range(3):
                if d-e<0: break
                if prev is not None: r=add(r,mul(P1i[e],prev[d-e]))
                if prev2 is not None: r=sub(r,mul(P2i[e],prev2[d-e]))
                if e>0: r=sub(r,mul(Li[e],cur[d-e]))
            if d<3:
                if b==0: r=add(r,ni[d])
                if b==1: r=sub(r,ni[d])
            r=mul(r,invL0)
            cur.append(r)
        r=Z0
        if tp is not None: r=add(r,mul(t1,tp))
        if tp2 is not None: r=sub(r,tp2)
        if b==0: r=add(r,tn)
        if b==1: r=sub(r,tn)
        tcur=divpos(r,tl)
        tot.append(tcur); rows.append(cur)
        prev2,prev=prev,cur; tp2,tp=tp,tcur
    # sanity: exact integers w_{b1}=coefficient; width
    width=max(c[1]-c[0] for row in rows[-1:] for c in row)
    print('   interval width log2',(width.bit_length()-PB),flush=True)
    X=Fr(36,100); assert th*z<X
    thp=[I(1)]
    for k in range(H+N+2): thp.append(mul(thp[-1],th_i))
    ith=[I(1)]; ithi=I(1/th)
    for k in range(N+2): ith.append(mul(ith[-1],ithi))
    zp=[I(z)]
    for k in range(H+1): zp.append(mul(zp[-1],zi))
    tail=z*(z/X)**H*W(X,y1)   # >= sum_{b>=H} z^{1+b} sum_j w_bj y1^j
    ti=(0,ce(tail*ONE))
    acc=[ti]*(N+1)            # sums already include theta^{-d}
    lo=[None]*N;up=[None]*N;su=[None]*N
    for b in range(H-1,-1,-1):
        for d in range(N if b< H else 0):
            c=rows[b][d]
            if d==0: c=sub(c,I(1))
            acc[d]=add(acc[d],mul(mul(c,ith[d]),zp[b]))
        acc[N]=add(acc[N],mul(sub(tot[b],I(1)),zp[b]))
        if b<N:
            h=b; l=[];u=[]
            for d in range(N):
                c=mul(acc[d],thp[h]); c=(max(c[0],0),c[1])
                f=th**(h-d); v=f*z**(1+max(h-d,0))/(1-z)
                if h>0 and d>=h-1:
                    s=d-h+1; v+=f*((z if s==0 else 0)+z*z/(1-z)**(s+1))
                l.append(fl(v*S)+(c[0]*S>>PB)); u.append(ce(v*S)+(-((-c[1]*S)>>PB)))
            c=mul(acc[N],thp[h])
            rs=z/(1-z)*(th/(th-1)+sum((th*z)**k for k in range(1,h+1)))
            if h>0: rs+=th*z+th*th*z*z/(th*(1-z)-1)
            su[h]=ce(rs*S)+(-((-c[1]*S)>>PB))
            lo[h]=l;up[h]=u
    return lo,up,su
def solve(M,rhs):  # non-rigorous (I-M)x=rhs on indices 1..N-1, scale S
    n=N-1
    A=[[-M[i+1][j+1]+(S if i==j else 0) for j in range(n)]+[rhs[i+1]] for i in range(n)]
    for k in range(n):
        p=A[k][k]; rk=A[k]
        for i in range(k+1,n):
            f=A[i][k]*S//p
            if f:
                ri=A[i]
                A[i]=ri[:k]+[0]+[x-f*y//S for x,y in zip(ri[k+1:],rk[k+1:])]
    x=[0]*n
    for i in range(n-1,-1,-1):
        x[i]=(A[i][n]*S-sum(A[i][j]*x[j] for j in range(i+1,n)))//A[i][i]
    return [S]+x
def bounds(z):
    lo,up,su=section(z)
    delta=S//10**DEL
    t=[su[h]-sum(lo[h]) for h in range(N)]; assert min(t)>=0
    m=10**8
    u=solve(lo,[lo[h][0]-m for h in range(N)]); u=[max(x,0) for x in u]
    v=solve(up,[up[h][0]+ce(Fr(delta*t[h],S))+m for h in range(N)])
    assert u[0]==v[0]==S and min(v)>0
    Lz=Uz=None
    for h in range(N):
        a=sum(p*q for p,q in zip(lo[h],u)); b=sum(p*q for p,q in zip(up[h],v))+delta*t[h]
        if h: assert a>=u[h]*S and b<=v[h]*S,h
        else: Lz=Fr(a,S*S);Uz=Fr(b,S*S)
    # h>=N
    e=[max(x-delta,0) for x in v]; q=Fr(4,5); K=max(Fr(e[d],S)/q**d for d in range(N))
    K=Fr(ce(K*1000),1000)
    assert all(Fr(e[d],S)<=K*q**d for d in range(N))
    X=Fr(36,100);X2=Fr(42,100)
    c0=th*z+th*th*z*z/(th*(1-z)-1)+z/(1-z)*(th/(th-1)+th*z/(1-th*z))+z*(th*z/X)**N*W(X,z/(1-1/th))
    tot=Fr(delta,S)*c0+th*z/(1-z)*Fr(e[N-1],S)+z/(1-z)*sum((th*z)**(N-d)*Fr(e[d],S) for d in range(N))+K*z*(th*z/X2)**N*W(X2,z/(1-q/th))
    print('   const part %.4f, tail/delta %.6f, K %.3f'%(float(c0),float(tot*S/delta),float(K)))
    assert tot<Fr(delta,S)
    return Lz,Uz
def dec(x,n,up_):
    v=x*10**n; k=ce(v) if up_ else fl(v); s=str(k).rjust(n+1,'0'); return s[:-n]+'.'+s[-n:]
if __name__=='__main__':
    t0=time.time()
    from mpmath import mp,mpf
    mp.dps=60
    mode=sys.argv[4]
    if mode=='authors':
        a=Fr('0.15485000383509474824221983174389360'); b=a+Fr(2,10**35); ep=Fr(1,10**21)
        G=(35,24)
    else:
        r=Fr(int(mpf(10)**45/mpf(sys.argv[5])),10**45); w=Fr(1,10**int(sys.argv[6])); a=r-w;b=r+w; ep=Fr(1,10**int(sys.argv[7])); G=(45,32)
    R=[]
    for z in (a-ep,a,b,b+ep):
        R.append(bounds(z)); print(float(z),'L-1,U-1 =',mp.nstr(mpf(int((R[-1][0]-1)*10**90))/mpf(10)**90,25),mp.nstr(mpf(int((R[-1][1]-1)*10**90))/mpf(10)**90,25),'%.0fs'%(time.time()-t0),flush=True)
    (_,U0),(La,Ua),(Lb,Ub),(_,U3)=R
    assert Ua<1<Lb
    mm=(La-U0)/ep; mp_=(U3-Lb)/ep; assert mm>0
    mu=(1/b,1/a); c=(1/(b*mp_),1/(a*mm))
    print('PROVED mu in',dec(mu[0],G[0],0),dec(mu[1],G[0],1)); print('PROVED c in',dec(c[0],G[1],0),dec(c[1],G[1],1))
    A=(Fr('6.45786228759112855013093322101675'),Fr('6.45786228759112855013093322101676'),Fr('0.011770383628688851479'),Fr('0.011770383628688851501'))
    print('inside the claimed intervals:',A[0]<mu[0] and mu[1]<A[1],A[2]<c[0] and c[1]<A[3])
