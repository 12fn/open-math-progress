import sympy as sp, sys
from sympy import Matrix, Poly, symbols, factor_list
z,u,t=symbols('z u t')
def desc(c): return sum(a*u**(len(c)-1-i) for i,a in enumerate(c))
F={34:u*(u-4)**2*desc([1,-13,57,-89,21,-1])*desc([1,-21,177,-757,1697,-1821,700,-100,4]),
36:u**2*(u-1)*(u-4)**2*desc([1,-18,123,-388,531,-207,9])**2,
38:u**2*(u-2)*(u-3)*(u-5)**4*(u**2-5*u+2)*desc([1,-9,23,-13,2])**2,
40:(u-1)*(u-5)**2*desc([1,-20,158,-620,1246,-1210,545,-100,5])**2}
def charpoly(A): # Faddeev-LeVerrier, exact ints
    n=len(A);M=[[0]*n for _ in range(n)];c=[1]
    for k in range(1,n+1):
        M=[[sum(A[i][l]*M[l][j] for l in range(n))+(c[-1]*A[i][j]) for j in range(n)] for i in range(n)]
        tr=sum(M[i][i] for i in range(n)); assert tr%k==0
        c.append(-tr//k)
    return c
def cp(A):
    n=len(A); B=[[0]*n for _ in range(n)]; c=[1]
    # N_k = A*(N_{k-1}+c_{k-1} I), c_k=-tr/k
    N=[[0]*n for _ in range(n)]
    for k in range(1,n+1):
        T=[[N[i][j]+(c[-1] if i==j else 0) for j in range(n)] for i in range(n)]
        N=[[sum(A[i][l]*T[l][j] for l in range(n) if A[i][l]) for j in range(n)] for i in range(n)]
        tr=sum(N[i][i] for i in range(n)); assert tr%k==0
        c.append(-tr//k)
    return c
for v in (34,36,38,40):
    rows=[l.split() for l in open(f'bip{v}.txt')]
    rows.sort(key=lambda r:int(r[1])); assert len(rows)==1 or rows[0][1]!=rows[1][1]
    w=rows[0]; adj=[set() for _ in range(v)]
    for e in w[3:]:
        a,b=map(int,e.split('-'));adj[a].add(b);adj[b].add(a)
    col={0:0};q=[0]
    for x in q:
        for y in adj[x]:
            if y not in col: col[y]=1-col[x];q.append(y)
            assert col[y]!=col[x]
    L=[i for i in range(v) if col[i]==0];R=[i for i in range(v) if col[i]==1]
    s=v//2; assert len(L)==s and all(len(a)==3 for a in adj)
    def full(sel):
        return [[int((j in adj[i])==sel and col[i]!=col[j]) for j in range(v)] for i in range(v)]
    c=cp(full(True)); d=cp(full(False))
    P=Poly(c,z); D=Poly(d,z); Q=Poly(F[v].subs(u,z**2),z)
    assert P==Poly(z**2-9,z)*Q; assert D==Poly(z**2-(s-3)**2,z)*Q
    fl=factor_list(sp.expand(F[v]),u); print(v,'c8',w[1],'aut',w[2],'charpoly ok; irreducible factors',[(str(a),b) for a,b in fl[1]])
    fams=[(s,1)]+([(s//2,2)] if v in(36,40) else [])
    for p,f in fams:
        n=4*p-1;d0=p-3;x=p*t+d0;Lp=p*t+2*p-6
        if f==1: r=n-10; assert r==4*d0+1; num=4*(t+1)*D.as_expr().subs(z,x)**2; den=t**2; cl=4*p**2*(t+1)*Lp**2*F[v].subs(u,x**2)**2
        else: r=n-11; assert r==4*d0 and p<2*d0<2*p; num=4*(p*t+2*d0)*D.as_expr().subs(z,x);den=(t-1)*(p*(t+1)+2*d0);cl=4*p*Lp*F[v].subs(u,x**2)
        assert Poly(num,t)==Poly(cl,t)*Poly(den,t); assert Poly(cl,t).degree()==n and Poly(cl,t).LC()==4*p**(4*p)
        print('  P',(n,r),'ok')
# normalisation test against the published P(27,16,t)
y=7*t; Q28=(u-1)*(u*(u-4)**2-1)**4; pub=28*(y+3)*(y+5)*(y+8)*(y**3+12*y**2+44*y+49)**4*(y**3+12*y**2+44*y+47)**4
print('P(27,16) formula shape vs published', sp.expand(28*(y+8)*Q28.subs(u,(y+4)**2)-pub)==0)
