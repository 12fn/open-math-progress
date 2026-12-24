# (i) Theorem 6.3 of arXiv:1505.00843v3 at xi = 1 and xi not 1, as printed and with one or two changes.
# (ii) A word with all grey letters in front has a weight for r = 0 at shifted rates (not used in the paper).
# Written by the AI referee of the notes behind the paper; only labels and comments were adapted.
import random
from fractions import Fraction as F
from definition import weights_by_tableaux as W, words
random.seed(8)
def rf(): return F(random.choice([-1,1])*random.randint(1,30),random.randint(31,47))
def po(x,q,n):
    r=F(1)
    for i in range(n): r*=1-x*q**i
    return r
def G(N,r,a,b,c,d,q,xi,fixM,fixj):
    M=a*b*c*d; t=F(0)
    for k in range(r,N+1):
        f=po(q,q,k)/po(q,q,r)/po(q,q,k-r)*po(a*b*q**r,q,k-r)*po(a*c*q**r/xi,q,k-r)*po(a*d*q**r,q,k-r)/po(M if fixM else M*q,q,k+r)
        for j in range(k+1):
            t+=f*q**(k-j*j)*a**(-2*j)*(xi**j if fixj else 1)*(1+xi+a*q**j+xi/(a*q**j))**N/(po(q,q,j)*po(xi*q**(1-2*j)/a**2,q,j)*po(q,q,k-j)*po(q**(2*j+1)*a*a/xi,q,k-j))
    return t
for xi in (F(1),rf()):
    for fm,fj in((0,0),(1,0),(0,1),(1,1)):
        res=[]
        for n,r in((1,0),(2,0),(1,1),(2,1),(1,2)):
            a,b,c,d,q=[rf() for _ in range(5)];q=abs(q);al=(1-q)/((1+a)*(1+c));be=(1-q)/((1+b)*(1+d));ga=-a*c*al;de=-b*d*be
            lam=F(1)
            for i in range(2*r,2*r+n): lam*=al*be-ga*de*q**i
            z=sum(W(w,al,be,ga,de,q)*xi**w.count('D') for w in words(n,r))
            res.append(z==lam/(1-q)**n*G(n+r,r,a,b,c,d,q,xi,fm,fj)/G(r,r,a,b,c,d,q,xi,fm,fj))
        print('xi =',xi,'| (abcd):',fm,'| (a^2/xi)^-j:',fj,'|',res)
c0=0
for n in range(1,5):
    for r in range(0,3):
        al,be,ga,de,q=[abs(rf()) for _ in range(5)]; k=q**r+(al+ga*q**r)*sum(q**i for i in range(r))
        for w in words(n,0): assert W('A'*r+w,al,be,ga,de,q)==k**n*W(w,al/k,be,ga*q**(2*r)/k,de,q); c0+=1
print('p(A^r w; al,be,ga,de) = k^n p(w; al/k,be,q^(2r) ga/k,de), k=q^r+(al+q^r ga)[r]:',c0,'words OK')
