"""Theorem 13, needed by the proof (exact, python-flint). Without an argument: 2 and 3 sites. With the argument 4: 4 sites.
One inner bond k varies (its mean rate is 1), the other rates are free variables r_i, the frequency is w, and W = w^2. The program computes
Re g_k (iw-A)^{-1} Q_k pi = F_g F_q N / (d^2 |p(iw)|^2) with polynomials d, F_g, F_q that have positive coefficients, and shows that N < 0 for all positive r_i and W:
every coefficient of N is negative, except single ones that two negative terms absorb (inequality of the arithmetic and geometric mean)."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and sys.argv[1:] not in ([],['4']): raise SystemExit('unknown argument')
import itertools
from flint import fmpz_mpoly_ctx,Ordering
def run(L,k):
    names=['r%d'%i for i in range(L+1) if i!=k]+['W'];C=fmpz_mpoly_ctx.get(names,Ordering.degrevlex);gens=C.gens();W=gens[-1];it=iter(gens[:-1])
    c=C.constant;O=c(0);r=[c(1) if i==k else next(it) for i in range(L+1)]
    S=list(itertools.product((0,1),repeat=L));I={s:i for i,s in enumerate(S)};n=len(S);Q=[];e=[0]*n
    for b in range(L+1):
        M={}
        for s in S:
            if (b==0 or s[b-1]) and (b==L or not s[b]):
                t=list(s)
                if b:t[b-1]=0
                if b<L:t[b]=1
                i,j=I[tuple(t)],I[s];M[i,j]=1;M[j,j]=-1
                if b==0:e[j]=1
        Q.append(M)
    A=[[O]*n for _ in S]
    for b in range(L+1):
        for (i,j),x in Q[b].items():A[i][j]=A[i][j]+r[b]*x
    def dot(x,y):
        s=O
        for p,q in zip(x,y):
            if p!=0 and q!=0:s=s+p*q
        return s
    m=n-1;B=[[A[i][j]-A[i][0] for j in range(1,n)] for i in range(1,n)]
    nz=[[(j,B[i][j]) for j in range(m) if B[i][j]!=0] for i in range(m)]
    N=[[c(int(i==j)) for j in range(m)] for i in range(m)];Ns=[N];cs=[c(1)]
    for t in range(1,m+1):
        MN=[]
        for i in range(m):
            row=[O]*m
            for l,x in nz[i]:row=[u+x*v for u,v in zip(row,N[l])]
            MN.append(row)
        tr=O
        for i in range(m):tr=tr+MN[i][i]
        ct=(-tr)/t;assert ct*t==-tr;cs.append(ct);N=[[MN[i][j]+ct if i==j else MN[i][j] for j in range(m)] for i in range(m)]
        if t<m:Ns.append(N)
    assert all(x==0 for y in N for x in y)
    G=Ns[-1];d=cs[-1];pos=lambda p:min(p.coeffs())>0
    x=[dot(G[i],[A[j][0] for j in range(1,n)]) for i in range(m)];s=O
    for y in x:s=s+y
    pi=[d-s]+x;assert pos(d) and all(pos(p) for p in pi) and all(dot(R,pi)==0 for R in A),'stationary law'
    Jn=r[0]*dot([c(y) for y in e],pi)
    # content of (pi,d) and of (h,d)
    def content(v):
        f=v[0]
        for y in v[1:]:
            if y!=0:f=f.gcd(y)
        return f if f.leading_coefficient()>0 else -f
    v=[r[0]*(e[j]-e[0]) for j in range(1,n)];h=[O]+[dot(v,[G[i][j] for i in range(m)]) for j in range(m)]
    assert all(dot(h,[A[i][j] for i in range(n)])+d*r[0]*e[j]==Jn for j in range(n))
    act=lambda j:[(i,x) for (i,l),x in Q[k].items() if l==j]
    g=[O]*n;q=[O]*n
    for (i,j),x_ in Q[k].items():g[j]=g[j]+h[i]*x_;q[i]=q[i]+pi[j]*x_
    if k==0:g=[y+d*z for y,z in zip(g,e)]
    gr=[g[j]-g[0] for j in range(1,n)];qr=q[1:];Fg=content([y for y in gr if y!=0]);Fq=content([y for y in qr if y!=0])
    if not pos(Fg):Fg=c(1)
    assert pos(Fg) and pos(Fq);gr=[y//Fg for y in gr];qr=[y//Fq for y in qr]
    nu=[]
    for N in Ns:
        Nq=[dot(N[i],qr) if gr[i]!=0 else O for i in range(m)];nu.append(dot(gr,Nq))
    ex=O
    for t,x_ in enumerate(nu):
        for s_,y_ in enumerate(cs):
            i=m-1-t;j=m-s_
            if (i-j)%2==0:ex=ex+x_*y_*W**((i+j)//2)*(-1)**((i-j)//2%2) # real part of (iw)^i times the conjugate of (iw)^j
    return C,ex,dict(names=names,d=d,Fg=Fg,Fq=Fq,cs=cs)
TERMS={(2,1):15,(3,1):1915,(3,2):1915,(4,1):511178,(4,2):546299,(4,3):511178};PLUS={(4,1):[4],(4,3):[4]}
def decide(L,k):
    C,ex,_=run(L,k);co=ex.coeffs();plus=[int(x) for x in co if x>0]
    print('%d sites, bond %d varies: %d terms, positive coefficients %s'%(L,k,len(co),plus),flush=True)
    assert len(co)==TERMS[L,k] and plus==PLUS.get((L,k),[]),'number of terms, or the positive coefficients of N'
    if plus: # each positive term c*x^m must be absorbed: c1*x^(m+u)+c2*x^(m-u) with c1,c2<0 and 4*c1*c2>=c^2, each pair used once
        D={tuple(map(int,m)):int(x) for m,x in ex.to_dict().items()};used=set()
        for m,x in D.items():
            if x<=0:continue
            ok=False
            for u in itertools.product((-2,-1,0,1,2),repeat=len(m)):
                p=tuple(a+b for a,b in zip(m,u));q=tuple(a-b for a,b in zip(m,u))
                if any(u) and D.get(p,0)<0 and D.get(q,0)<0 and 4*D[p]*D[q]>=x*x and not {p,q}&used:
                    used|={p,q};ok=True;print('   the coefficient %d is absorbed by the coefficients %d and %d'%(x,D[p],D[q]));break
            assert ok,'a positive coefficient is not absorbed'
if __name__=='__main__':
    for L in ((4,) if sys.argv[1:] else (2,3)):
        for k in range(1,L):decide(L,k)
    print('CHECK PASSED')
