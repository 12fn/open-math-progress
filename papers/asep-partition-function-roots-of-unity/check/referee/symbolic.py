# Statements quoted from arXiv:1505.00843 (matrices, Corollary 6.2, Theorems 6.1 and 6.3), Corollary 8 and Lemma 6 of the paper. Needs sympy.
# Written by the AI referee of the notes behind the paper; only labels and comments were adapted.
import random, itertools, sympy as sp
from fractions import Fraction as F
from definition import weights_by_tableaux, words
random.seed(5)
def rf(): return F(random.choice([-1,1])*random.randint(1,30),random.randint(31,47))
def poch(x,q,n):
    r=F(1)
    for i in range(n): r*=1-x*q**i
    return r
def gb(n,k,q): return poch(q,q,n)/poch(q,q,k)/poch(q,q,n-k)
def rates(a,b,c,d,q): 
    al=(1-q)/((1+a)*(1+c)); be=(1-q)/((1+b)*(1+d)); return al,be,-a*c*al,-b*d*be
def An(n,a,b,c,d,q):
    M=a*b*c*d; t=q**n
    num=(1-t/q*M)*(1-t*q)*(1-t*a*b)*(1-t*a*c)*(1-t*a*d)*(1-t*b*c)*(1-t*b*d)*(1-t*c*d)
    return num/((1-t*t/q*M)*(1-t*t*M)**2*(1-t*t*q*M))
def mats(K,a,b,c,d,q):
    M=a*b*c*d; D=[[F(0)]*K for _ in range(K)]; E=[[F(0)]*K for _ in range(K)]
    for n in range(K):
        pre=q**(n-1)/((1-q**(2*n-2)*M)*(1-q**(2*n)*M))
        D[n][n]=pre*(b*d*(a+c)+(b+d)*q-M*(b+d)*q**(n-1)-(b*d*(a+c)+M*(b+d))*q**n-b*d*(a+c)*q**(n+1)+a*b*b*c*d*d*(a+c)*q**(2*n-1)+M*(b+d)*q**(2*n))
        E[n][n]=pre*(a*c*(b+d)+(a+c)*q-M*(a+c)*q**(n-1)-(a*c*(b+d)+M*(a+c))*q**n-a*c*(b+d)*q**(n+1)+a*a*b*c*c*d*(b+d)*q**(2*n-1)+M*(a+c)*q**(2*n))
        if n+1<K:
            den=(1-q**n*a*c)*(1-q**n*b*d); A=An(n,a,b,c,d,q)
            D[n][n+1]=F(1); D[n+1][n]=-q**n*b*d/den*A; E[n][n+1]=-q**n*a*c; E[n+1][n]=A/den
    return D,E
def mm(A,B): return [[sum((A[i][k]*B[k][j] for k in range(len(B)) if A[i][k] and B[k][j]),F(0)) for j in range(len(B[0]))] for i in range(len(A))]
K=9
for rep in range(3):
    a,b,c,d,q,xi=[rf() for _ in range(6)]; q=abs(q)
    al,be,ga,de=rates(a,b,c,d,q); d0,e0=mats(K,a,b,c,d,q)
    I=lambda i,j:F(int(i==j))
    D=[[(I(i,j)+d0[i][j])/(1-q) for j in range(K)] for i in range(K)]; E=[[(I(i,j)+e0[i][j])/(1-q) for j in range(K)] for i in range(K)]
    DE,ED=mm(D,E),mm(E,D)
    for i in range(K-2):
        for j in range(K-2): assert DE[i][j]-q*ED[i][j]==D[i][j]+E[i][j]
        assert al*E[0][i]-ga*D[0][i]==I(0,i); assert be*D[i][0]-de*E[i][0]==I(0,i)
    # three-term recurrence of Askey-Wilson
    M=a*b*c*d; s=a+b+c+d; s1=1/a+1/b+1/c+1/d
    for n in range(K-1):
        Bn=q**(n-1)/((1-q**(2*n-2)*M)*(1-q**(2*n)*M))*((1+q**(2*n-1)*M)*(q*s+M*s1)-q**(n-1)*(1+q)*M*(s+q*s1))
        assert d0[n][n]+e0[n][n]==Bn
        assert (d0[n][n+1]+e0[n][n+1])*(d0[n+1][n]+e0[n+1][n])==An(n,a,b,c,d,q)
    # change of parameters: use sqrt(xi)=x, both directions
    x=rf(); xi2=x*x
    for name,p2 in (('a/sqrt(xi), b sqrt(xi)',(a/x,b*x,c/x,d*x)),('a sqrt(xi), b/sqrt(xi) (printed Cor 6.2)',(a*x,b/x,c*x,d/x))):
        d1,e1=mats(K,*p2,q); ok=True
        for n in range(K-1):
            ok&= xi2*d0[n][n]+e0[n][n]==x*(d1[n][n]+e1[n][n])
            ok&= (xi2*d0[n][n+1]+e0[n][n+1])*(xi2*d0[n+1][n]+e0[n+1][n])==xi2*(d1[n][n+1]+e1[n][n+1])*(d1[n+1][n]+e1[n+1][n])
        if rep==0: print('xi d + e ~ sqrt(xi)(d+e)(a\',..) with',name,':',ok)
    # Theorem 6.1: C^{n+r}_{0r}/C^r_{0r} times lambdas = Z from tableaux
    def Z(n,r,xi): return sum(weights_by_tableaux(w,al,be,ga,de,q)*xi**w.count('D') for w in words(n,r))
    C=[[xi*D[i][j]+E[i][j] for j in range(K)] for i in range(K)]
    pw=[[[I(i,j) for j in range(K)] for i in range(K)]]
    for _ in range(6): pw.append(mm(pw[-1],C))
    def GG(N,r,fix,abm):
        def Fk(k): return (-a)**r*q**(r*(r-1)//2)*gb(k,r,q)*poch(a*b,q,r)*poch(a*c/xi,q,r)*poch(a*d,q,r)*poch(b*c,q,r)*poch(b*d*xi,q,r)*poch(c*d,q,r)*poch(q,q,r)*poch(M*q**(r-1),q,r)*poch(a*b*q**r,q,k-r)*poch(a*c*q**r/xi,q,k-r)*poch(a*d*q**r,q,k-r)/poch(M*(1 if fix else q),q,k+r)
        tot=F(0)
        for k in range(r,N+1):
            for j in range(k+1):
                tot+=Fk(k)*q**(k-j*j)*(a*a)**(-j)*xi**j*(1+xi+a*q**j+xi/(a*q**j))**N/(poch(q,q,j)*poch(xi*q**(1-2*j)/a**2,q,j)*poch(q**(2*j+1)*a*a/xi,q,k-j)*poch(q,q,k-j)) if abm else \
                     Fk(k)*q**(k-j*j)*(a*a)**(-j)*(1+xi+a*q**j+xi/(a*q**j))**N/(poch(q,q,j)*poch(xi*q**(1-2*j)/a**2,q,j)*poch(q**(2*j+1)*a*a/xi,q,k-j)*poch(q,q,k-j))
        return tot
    res={}
    for n,r in [(1,0),(2,0),(1,1),(2,1),(1,2),(3,0),(2,2)]:
        z=Z(n,r,xi); lam=F(1)
        for i in range(2*r,2*r+n): lam*=al*be-ga*de*q**i
        assert z==lam*pw[n+r][0][r]/pw[r][0][r]
        for fix in(0,1):
            for abm in (0,1):
                ok= z==lam/(1-q)**n*GG(n+r,r,fix,abm)/GG(r,r,fix,abm); res.setdefault((fix,abm),[]).append(ok)
    if rep==0:
        for (fix,abm),v in res.items(): print('Thm 6.3 with','(abcd)' if fix else '(abcdq) as printed','and','xi^j a^-2j' if abm else 'a^-2j as printed',v)
print('matrices, recurrence, Theorem 6.1 OK')
# two identities of the notes, symbolically; the paper does not use them
a,b,c,d,q,x=sp.symbols('a b c d q x'); al=(1-q)/((1+a)*(1+c)); be=(1-q)/((1+b)*(1+d)); ga=-a*c*al; de=-b*d*be
A0=1-q-al+ga; B0=1-q-be+de
th=(al*be-x**2*ga*de)**2-x*(al*B0+x*de*A0)*(be*A0+x*ga*B0)
print('product of four factors as a polynomial in the rates:',sp.simplify(sp.together(th-(al*be)**2*(1-x*a*b)*(1-x*c*d)*(1-x*a*d)*(1-x*b*c))).equals(0))
t=(1-x)/(1-q); l1U=de*x**2+al*(x+be*t+de*x*t); l1V=be+ga*(x+be*t+de*x*t); s=a+c;P=a*c;m=b+d;Q=b*d
print('auxiliary identities:',sp.simplify((1-q)*l1U/(al*be)-(1+x*m-x**2*(Q*s+P*Q)))==0, sp.simplify((1-q)*l1V/(al*be)-(1+s-x*P*m-x**2*P*Q))==0)
# the q-Pfaff-Saalschuetz sum, used in the derivation of (4) in the notes
for rep in range(40):
    a,b,c,d,q=[rf() for _ in range(5)]; q=abs(q); r=random.randint(0,5);k=random.randint(0,7);M=a*b*c*d
    lhs=sum(poch(q**-r,q,m)*poch(M*q**(r-1),q,m)*poch(a*b*q**k,q,m)*q**m/(poch(a*b,q,m)*poch(M*q**k,q,m)*poch(q,q,m)) for m in range(r+1))
    rhs=poch(q**(1-r)/(c*d),q,r)*poch(q**-k,q,r)/(poch(a*b,q,r)*poch(q**(1-r-k)/M,q,r)); assert lhs==rhs
    if k>=r: assert poch(q**-k,q,r)==(-1)**r*q**(-r*k+r*(r-1)//2)*poch(q,q,k)/poch(q,q,k-r) and poch(q**(1-r-k)/M,q,r)==(-1/M)**r*q**(-r*k-r*(r-1)//2)*poch(M*q**k,q,r)
print('q-Pfaff-Saalschuetz as used: OK')
# lowest part of the weights (not used in the paper), Corollary 8, lowest part of the total
al,be,ga,de,q,T=sp.symbols('al be ga de q T')
def low(w,v):
    p=sp.expand(weights_by_tableaux(w,*v)); return p
n5=0
for n,r in [(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(2,2),(3,1)]:
    ws=list(words(n,r))
    for w in ws:
        p=sp.Poly(low(w,(al,be,ga,de,q)),al,be,ga,de); lo=sum(cf*al**m[0]*be**m[1]*ga**m[2]*de**m[3] for m,cf in p.terms() if sum(m)==n)
        assert min(map(sum,p.monoms()))==n and p.total_degree()<=2*n
        inv=sum(1 for i in range(len(w)) for j in range(i+1,len(w)) if w[i]+w[j] in('DE','DA','AE')); j=w.count('E');k=w.count('D')
        f=q**inv*sp.prod([al+q**(r+i)*de for i in range(k)])*sp.prod([be+q**(r+i)*ga for i in range(j)]); assert sp.expand(lo-f)==0; n5+=1
    g=0
    for w in ws: g=sp.gcd(g,sp.expand(weights_by_tableaux(w,al,al,ga,ga,q)))
    cl=sp.prod([al+q**k*ga for k in range(r,r+(n+1)//2)]); assert sp.expand(g-cl)==0 or sp.expand(g+cl)==0,(n,r,sp.factor(g))
    g4=0
    for w in ws: g4=sp.gcd(g4,sp.expand(weights_by_tableaux(w,al,be,ga,de,q)))
    assert g4==1
print('lowest parts:',n5,'words; Corollary 8, and gcd = 1 for four free rates: OK')
Z=sum(weights_by_tableaux(w,T,T,T,T,q) for w in words(2,1)); print('r=1,n=2 equal rates, lowest part:',sp.factor(sp.Poly(sp.expand(Z),T).coeff_monomial(T**2)))
# Lemma 6 by direct counting, all p, p', no assumption p<=p'
bad=tot=0
for L in range(2,11):
    mult=lambda lo,hi:any(t%L==0 for t in range(lo,hi+1))
    for r in range(0,2*L+1):
        R=r%L
        for n in range(1,3*L+3):
            for i in list(range(L))+[None]:
                for j in range(L):
                    e=j if i is None else i+j
                    nz=False
                    for s in range(n+1):
                        if (r+s)//L-r//L-s//L: continue
                        if i is not None and mult(r-i,r-i+s-1): continue
                        if mult(2*r-e+s,2*r-e+n-1): continue
                        nz=True;break
                    if i is None: cl=R>=1 and (1+e-R)%L<=(n+r)%L<=R-1
                    else:
                        p,pp=(i-r)%L,(j-r)%L; cl=n>=p+pp+1-(L if p+pp+R>=2*L-1 else 0)
                    tot+=1; bad+= cl==nz
print('Lemma 6:',tot,'cases, bad',bad)
