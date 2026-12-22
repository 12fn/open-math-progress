import sympy as sp, itertools
from collections import defaultdict
q,z,t=sp.symbols('q z t')
br={}
for l in open('brute.out'):
    a=list(map(int,l.split())); c=a[3:]
    while len(c)>1 and c[-1]==0:c.pop()
    br[a[0],a[1],a[2]]=c
def trim(c):
    c=list(c)
    while len(c)>1 and c[-1]==0:c.pop()
    return c
# --- recursion exactly as printed in Section 2, polys as dict power->coef
def rec(k,N):
    A={(0,(0,)*k):{0:1}}; out=[]
    for m in range(N+1):
        s=defaultdict(int)
        for (h,b),p in A.items():
            if h==0:
                for e,c in p.items(): s[e]+=c
        out.append([s[i] for i in range(max(s)+1)])
        B=defaultdict(lambda:defaultdict(int))
        for (j,b),p in A.items():
            tt=b[:-1]; w=1 if b[-1]==1 and sum(b)<=j else 0
            for e,c in p.items():
                B[j+1,(1,)+tt][e]+=c
                for h in range(j+1): B[h,(0,)+tt][e+w]+=c
        A={x:dict(y) for x,y in B.items()}
    return out
R={}
bad=0
for k in range(1,8):
    R[k]=rec(k,13 if k<6 else 10)
    for n in range(11):
        if trim(R[k][n])!=br[321,n,k]: bad+=1;print('321 mismatch',n,k)
        f=R[k][n];d=max(n-k,0); g=[0]*(d+1)
        for i,c in enumerate(trim(f)): g[d-i]+=c
        if trim(g)!=br[123,n,k]: bad+=1;print('123 mismatch',n,k)
print('recursion vs brute n<=10,k<=7 (both patterns): mismatches',bad)
# --- general matrix system (1),(2), truncated series with integer q values, exact
def matF(k,N,Q):
    s=2**(k-1); W=list(itertools.product((0,1),repeat=k)); ix={w:i for i,w in enumerate(itertools.product((0,1),repeat=k-1))}
    def M(j):
        X=[[0]*(2*s) for _ in range(s)]
        for c,b in enumerate(W): X[ix[b[:-1]]][c]=Q if (b[-1]==1 and sum(b)<=j) else 1
        return X
    J=[[1 if ix[b[:-1]]==r else 0 for b in W] for r in range(s)]
    # series matrices: list of N+1 int matrices
    Z=lambda a,b:[[0]*b for _ in range(a)]
    def mul(A,B): return [[sum(x*y for x,y in zip(r,c) if x and y) for c in zip(*B)] for r in A]
    def add(A,B): return [[x+y for x,y in zip(r,u)] for r,u in zip(A,B)]
    I=[[int(i==j) for j in range(s)] for i in range(s)]
    H=max(1,k-1)
    def solve(Rh,Bn): # B = z (Rh + Bn J)(B;I); Bn None => Bn=B
        B=[Z(s,s) for _ in range(N+1)]
        for m in range(1,N+1):
            up=Bn if Bn else B
            tot=Z(s,s)
            for a in range(m):
                L=mul(up[a],J)
                if a==0: L=add(L,Rh)
                E=[*B[m-1-a],*(I if m-1-a==0 else Z(s,s))]
                tot=add(tot,mul(L,E))
            B[m]=tot
        return B
    B=solve(M(H if H>=k else k),None)
    for h in range(H-1,0,-1): B=solve(M(h),B)
    J0=[r[:s] for r in J]
    a=[[[int(i==0)] for i in range(s)]]
    for m in range(1,N+1):
        tot=Z(s,1)
        for c in range(m):
            L=B[c] if c else add(I,B[0])
            tot=add(tot,mul(L,mul(J0,a[m-1-c])))
        a.append(tot)
    return [sum(x[0] for x in v) for v in a]
ok=True
for k in range(1,6):
    N={1:13,2:13,3:13,4:12,5:10}[k]
    for Q in range(0,N+1) if k<5 else (0,1,2,5,1000003):
        if matF(k,N,Q)!=[sum(c*Q**i for i,c in enumerate(R[k][n])) for n in range(N+1)]: ok=False;print('matrix mismatch',k,Q)
print('general matrix system (1),(2) vs recursion:',ok)
# --- k=2 closed form
N=13
u=z+(q-1)*z**2
def sq(x,N): # sqrt(1-4x)
    s=1
    for m in range(1,N+1): s-=2*sp.catalan(m-1)*x**m
    return s
def tr(e): 
    P=sp.Poly(sp.expand(e),z); return sum(P.coeff_monomial(z**i)*z**i for i in range(N+1))
D=tr((tr(sq(u,N))+tr(sq((1-q)*z**2,N)))/2)
d=[sp.expand(D).coeff(z,i) for i in range(N+1)]
f=[sp.Integer(1)]
for m in range(1,N+1): f.append(sp.expand(-sum(d[i]*f[m-i] for i in range(1,m+1))))
print('k=2 radical, symbolic q, n<=13:',all(sp.expand(f[n]-sum(c*q**i for i,c in enumerate(R[2][n])))==0 for n in range(N+1)))
# --- determinant of Section 5
w=t*(1-t);x=z*t;y=z*(1-t)
Mx=sp.Matrix([[w-x,-q*x,0,0],[0,w,-x,-q*x],[-y,-y,w,0],[0,0,-y,w-y]])
print('det identity:',sp.expand(Mx.det(method='berkowitz')-w**2*(w-z-(q-1)*z**2)*(w+(q-1)*z**2))==0)
# matrix is tI(1-t)-ztU-z(1-t)D
# --- k=3 printed formula, own series
def k3(N,Q):
    P=lambda a,b:[[1,a,0,0],[0,0,1,b],[0]*4,[0]*4]; QQ=lambda a,b:[[0]*4,[0]*4,[1,a,0,0],[0,0,1,b]]
    mul=lambda A,B:[[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
    add=lambda *A:[[sum(x) for x in zip(*r)] for r in zip(*A)]
    Z=[[0]*4 for _ in range(4)];I=[[int(i==j) for j in range(4)] for i in range(4)]
    B=[Z]
    for m in range(1,N+1):
        T=mul(P(Q,Q),B[m-1])
        if m==1:T=add(T,QQ(Q,Q))
        T=add(T,mul(B[m-1],QQ(1,1)))
        for a in range(m): T=add(T,mul(B[a],mul(P(1,1),B[m-1-a])))
        B.append(T)
    # L = z(P(q,1)+BP)L + z(I+B)Q
    L=[Z]
    for m in range(1,N+1):
        T=mul(add(I,B[0]) if m==1 else B[m-1],QQ(1,1)); T=add(T,mul(P(Q,1),L[m-1]))
        for a in range(m): T=add(T,mul(mul(B[a],P(1,1)),L[m-1-a]))
        L.append(T)
    a=[[[1],[0],[0],[0]]]
    for m in range(1,N+1):
        T=[[0]]*4
        for c in range(m): T=add(T,mul(add(I,L[0]) if c==0 else L[c],mul(P(1,1),a[m-1-c])))
        a.append(T)
    return [sum(x[0] for x in v) for v in a]
print('k=3 printed formula n<=13:',all(k3(13,Q)==[sum(c*Q**i for i,c in enumerate(R[3][n])) for n in range(14)] for Q in range(14)))
# --- k=1 known law A091156 closed form
C=sp.binomial
def kn(n,k):
    if k==0:return 1
    return C(n+1,k)*sum(C(k+j-1,k-1)*C(n+1-k,n-2*k-j) for j in range(0,n-2*k+1))/sp.Integer(n+1)
print('k=1 vs A091156 formula:',all(trim(R[1][n])==trim([kn(n,k) for k in range(n//2+1)]) for n in range(14)))
print('k=3 first rows',R[3][:6])
for k in range(1,6): print('q=0, k=',k,[r[0] for r in R[k]])
# Hankel test of rationality at q=0
for k in range(1,6):
    s=[sum(c*0**i for i,c in enumerate(r)) for r in rec(k,24)] if k<5 else [r[0] for r in rec(k,20)]
    out=[]
    for m in range(1,(len(s)-3)//2): out.append(sp.Matrix(m+1,m+1,lambda i,j:s[3+i+j]).rank())
    print('q=0 k',k,'Hankel ranks (shift 3)',out)
