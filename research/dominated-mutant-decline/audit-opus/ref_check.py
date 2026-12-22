"""Referee's independent checks. Exact rationals unless stated. Nothing is imported from the author."""
from fractions import Fraction as Q
import random, math
import sympy as sp
random.seed(1222)

def fitness(a,b,c,d,w,N,i):           # paper eqs (3),(4)
    return (1-w+w*Q(a*(i-1)+b*(N-i))/(N-1), 1-w+w*Q(c*i+d*(N-i-1))/(N-1))
def chain(a,b,c,d,w,N,rule="BD"):     # absorption probabilities from the raw up/down/stay probabilities
    up,dn=[0]*(N+1),[0]*(N+1)
    for i in range(1,N):
        f,g=fitness(a,b,c,d,w,N,i)
        if rule=="BD":                # paper eqs (5),(6)
            t=i*f+(N-i)*g; up[i]=i*f/t*Q(N-i,N); dn[i]=(N-i)*g/t*Q(i,N)
        elif rule=="DB":              # uniform death, the N-1 survivors compete to reproduce
            up[i]=Q(N-i,N)*(i*f)/(i*f+(N-i-1)*g); dn[i]=Q(i,N)*((N-i)*g)/((i-1)*f+(N-i)*g)
    # Thomas elimination of  (up+dn) h_i = up h_{i+1} + dn h_{i-1},  h_0=0,h_N=1 : h_i = e_i h_{i+1}
    e=[Q(0)]
    for i in range(1,N): e.append(up[i]/(up[i]+dn[i]-dn[i]*e[i-1]))
    h=[Q(0)]*(N+1); h[N]=Q(1)
    for i in range(N-1,0,-1): h[i]=e[i]*h[i+1]
    for i in range(1,N): assert h[i]==up[i]*h[i+1]+dn[i]*h[i-1]+(1-up[i]-dn[i])*h[i]
    return h
def rp():
    k=random.choice([0,0,1,2,3]); return Q(random.randint(1,10**k*9),random.choice([1,1,7,10**random.randint(0,3)]))
def dominated():
    while True:
        a,b,c,d=(rp() for _ in range(4)); a,c=sorted((a,c)); b,d=sorted((b,d))
        t=random.random()
        if t<.1: c=a
        elif t<.2: d=b
        elif t<.25: c=a; d=b
        elif t<.3: a=b
        elif t<.35: d=a if a>=b else d
        return a,b,c,d

# 1. main theorem and fixed initial count
n1=nk=0; cases={}
for _ in range(1500):
    a,b,c,d=dominated(); w=random.choice([Q(0),Q(1),Q(1),Q(1,2),Q(1,50),Q(49,50)])
    top=random.choice([4,8,16]); old=chain(a,b,c,d,w,2)
    for N in range(2,top):
        new=chain(a,b,c,d,w,N+1)
        assert new[1]<old[1]; n1+=1
        if w==0: assert old[1]==Q(1,N)
        for k in range(1,N): assert new[k]<old[k],(a,b,c,d,w,N,k); nk+=1
        old=new
print("k=1 comparisons",n1,"all-k comparisons",nk)

# 2. coverage of Theorems 1,2 (as printed) on weak dominance incl. ties
def T12(a,b,c,d):
    return (b<a and c<=d) or (b>=a and b*c<=a*d) or (c>=d>=b>=a) or (b*c>=a*d and c+d>=2*b and c<d)
def left(a,b,c,d): return (a>b and c>d) or (a<=b and c<d and b*c>a*d and c+d<2*b)
R=range(1,10); cnt=0
for a in R:
  for b in R:
    for c in range(a,10):
      for d in range(b,10):
        assert T12(a,b,c,d)!=left(a,b,c,d); cnt+=1
print("coverage table verified on",cnt,"integer games with ties")

# 3. the hump lemma, symbolically: m>=j>=1 ; F,G at (m,j)
a,b,j,m,p,q=sp.symbols('a b j m p q'); c=a+p; d=b+q
G=c*j+d*(m-j); F=a*(j-1)+b*(m+1-j); De=b*c-a*d
assert sp.expand(d*F-b*G-(d*(b-a)-De*j))==0
assert sp.expand(c*F-a*G-(c*(b-a)+De*(m-j)))==0
lhs=(G+d)*(G+c)*F-G*(F+b)*(F+a)
br=p*(j+1)+q*(m-j+1)-(b-a)
assert sp.expand(lhs-(G*F*br+c*d*F-a*b*G))==0
assert sp.expand(c*d*F-a*b*G-(a*b*(b-a)+p*b*(F-a*j)+q*a*(F-b*(m-j))+p*q*F))==0
assert sp.expand(F-a*j-((b-a)+b*(m-j)))==0 and sp.expand(F-b*(m-j)-(a*(j-1)+b))==0
print("extension identities OK")

# 4. exponential / Fermi: ratio exp(w(pi_B-pi_A)), real payoffs of either sign (mpmath, 60 digits)
from mpmath import mp,mpf,exp
mp.dps=60; ne=0
def expo(a,b,c,d,N):
    t=[mpf(1)]
    for i in range(1,N): t.append(t[-1]*exp((c*i+d*(N-i-1)-a*(i-1)-b*(N-i))/mpf(N-1)))
    s=sum(t); out=[mpf(0)]
    for x in t: out.append(out[-1]+x/s)
    return out
for _ in range(3000):
    s=random.choice([.1,1,5,30]); z=[mpf(random.uniform(-s,s)) for _ in range(4)]
    a_,c_=sorted(z[:2]); b_,d_=sorted(z[2:])
    if random.random()<.1:c_=a_
    if random.random()<.1:d_=b_
    old=expo(a_,b_,c_,d_,2)
    for N in range(2,random.choice([6,15,30])):
        new=expo(a_,b_,c_,d_,N+1)
        for k in range(1,N): assert old[k]-new[k]>0; ne+=1
        old=new
print("exponential comparisons",ne)
K=sp.symbols('u v D i'); u,v,D,i=K
E=lambda jj,M:(u*jj*(jj+1)/2+v*(jj*M-jj*(jj+1)/2)+D*jj)/M
Kj=lambda jj:(u-v)*jj*(jj+1)/2+D*jj
assert sp.simplify(E(j,m+1)-E(j,m)+Kj(j)/(m*(m+1)))==0
assert sp.simplify(m*(m+1)*(E(j+1,m+1)-E(j,m))-(m*(m+1)*v+(u-v)*(j+1)*(2*m-j)/2+D*(m-j)))==0
assert sp.expand((j+1)*(2*m-j)+i*(i+1)-(j+i+1)*(m-j+i)-m*(j+1-i))==0

# 5. death-birth counterexample, and sharpness of the two row inequalities
h2,h3=chain(1,100,2,101,Q(1),2,"DB"),chain(1,100,2,101,Q(1),3,"DB")
print("DB (1,100;2,101): rho2,rho3 =",h2[1],h3[1],float(h3[1])); assert h3[1]>h2[1]
for g in [(13,Q(1,2),3,1),(2,4,3,1)]:
    r=[chain(*g,Q(1),N)[1] for N in range(2,12)]
    print("drop one inequality",g,[round(float(x),4) for x in r], any(y>x for x,y in zip(r,r[1:])))

# 6. hump case of the extension: W nondecreasing, and W_j > max Q past the peak
n=u_=0
while n<4000:
    a,b,c,d=[Q(random.randint(1,10**random.randint(1,4))) for _ in range(4)]
    if not(a<b and a<=c and b<=d and b*c>a*d): continue
    m=random.randint(1,14)
    g=lambda k,M:(c*k+d*(M-k))/(a*(k-1)+b*(M+1-k))
    t=[Q(1)]; s=[Q(1)]
    for k in range(1,m+1): t.append(t[-1]*g(k,m))
    for k in range(1,m+2): s.append(s[-1]*g(k,m+1))
    q=[s[j]/t[j] for j in range(m+1)]; W=[s[j+1]/t[j] for j in range(m+1)]
    assert all(x<=y for x,y in zip(W,W[1:]))
    M=max(range(m+1),key=lambda j:q[j])
    for j in range(M+1,m+1): assert W[j]>q[M]; u_+=1
    n+=1
print("hump games",n,"past-peak indices",u_)
