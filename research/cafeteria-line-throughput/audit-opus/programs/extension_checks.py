from fractions import Fraction as F
import random,math,sys
src=open("sim_and_formula6.py").read(); exec(src[:src.index("for _ in range(4000)")])
exec(src[src.index("def d_rate"):src.index("nvec=nw=0")])
random.seed(5)
def fill(sel,M):
    rest=[x for x in range(1,M+1) if x not in sel.values()]; random.shuffle(rest); it=iter(rest)
    return [sel[i] if i in sel else next(it) for i in range(M)]
def wit(M):
    A=list(range(1,M+1))
    if M==2: return [1,2,2,1],2
    if M==4: return [1,2,3,4, 4,1,3,2, 4,1,2,3, 3,1,2,4],4
    if M%2: h=(M+1)//2; B={2*i:M-i for i in range(h)}; C={2*i:h-i for i in range(h)}
    else: h=M//2; B={2*i:M-i for i in range(h)}; C={2*i:h-i for i in range(h)}
    return A+fill(B,M)+fill(C,M),3
tau=lambda M:F(3,2) if M==2 else F(11,4) if M==4 else F(2*M+1,3) if M%2 else F(2*M,3)
for M in range(1,31):
    w,K=wit(M); assert len(w)==K*M and all(sorted(w[i*M:i*M+M])==list(range(1,M+1)) for i in range(K))
    assert d_rate(w)/K==tau(M),(M,d_rate(w))
    if M<=9: 
        T=physical(w*40,M); assert F(T[-1]-T[K*M*20-1],20)==d_rate(w)
print("witnesses ok 1..30, physical sim ok 1..9; throughput",[str(M/tau(M)) for M in range(1,13)])
for _ in range(20000):
    M=random.randint(1,12);K=random.randint(1,12);w=[]
    for _ in range(K):
        r=random.random();b=list(range(1,M+1))
        if r<.4: random.shuffle(b)
        elif r<.6: b=fill({2*i:M-i for i in range((M+1)//2)},M)
        elif r<.8: b=fill({2*i:(M+1)//2-i for i in range((M+1)//2)},M)
        w+=b
    T=lis([i+1+s for i,s in enumerate(w)])[-1]
    assert 3*T<=K*(2*M+1)+M-1
    if M%2==0 and M>=6: assert 3*T<=2*M*K+M
print("finite bounds ok")
# loads: symmetric line, quasi-concavity polynomial
L=lambda p,q,r:1/(1-(p*q+p*r+q*r)-p*p*r*r)
x=[F(1,20),F(1,10),F(3,20)];v=[L(a,1-2*a,a) for a in x];print("symmetric line",v,"gap",v[0]+v[2]-2*v[1])
mx=-9
for i in range(2001):
    u=-1+i/1000;Sm=1+(u+1)**2/8
    for j in range(401):
        S=abs(u)+(Sm-abs(u))*j/400
        Q=-2*S**3+(10-2*u)*S*S-(1-u)*(9-u)*S-u*(u*u+2*u+9)
        H=(u+1)**2/4+2-2*S
        if S>0:
            H1=(u+1)-4*u/S;H2=2-8*(S*S-u*u)/S**3
            assert abs((2*H*H2-H1*H1)*S**3-4*(S-u)*Q)<1e-9,(u,S)
        mx=max(mx,Q)
print("max Q on region",mx)
# curvature a_*
f=lambda a:a*a-(1-a+a*a)*(1-a*a);lo,hi=0.,1.
for _ in range(80):
    m=(lo+hi)/2
    if f(m)<0:lo=m
    else:hi=m
print("a_*",lo)
bad=0
for _ in range(200000):
    a=random.random();p=a*random.random();r=a-p;z=p*r;D=1-a+a*a-z-z*z;h=1e-4*a
    Fz=(1+2*z)**2*(a*a-4*z)+D*(a*a-1-6*z)
    g=lambda p:1/(1-a+a*a-p*(a-p)-(p*(a-p))**2)
    num=(g(p+h)+g(p-h)-2*g(p))/h/h; 
    if h<p<a-h and abs(num-2*Fz/D**3)>1e-3 and a>.05: bad+=1
print("curvature mismatches",bad)
