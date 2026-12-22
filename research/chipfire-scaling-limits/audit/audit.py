"""Run after rows.cpp. No external packages. Keep assertions enabled."""
import math as m
from fractions import Fraction as F
from random import Random
from collections import defaultdict
from itertools import product
rng = Random(1222)
rand = rng.randint
rows = {}
powers = [0,1,5,15,52,163,458,1359,4296,12890,38570]
hh = (2/m.pi)**(1/3), 3*(2*m.pi)**(-1/3)
bb = lambda h: (3**(2/3)/10, (5*h-.6*7.5**(2/3))/8)
print("asymptotic H interval",hh)
last = None
for line in open('rows.tsv'):
    M,N,T,width,early,far,h,b,*profile = line.split()
    M,N,T,width,early,far = map(int,(M,N,T,width,early,far))
    rows[M]=(N,T)
    assert M**2 <= 2*N**3 and 2*N**3<=9*M**2
    assert (M==1 or M**5<=512*T**3) and 64*T**3<=27*M**5
    assert (5*(18*T+4*M))**3 >= (9*M)**3*(3*M)**2
    assert 4*(5*((30*N-13)*M-48*T))**3 >= (18*M)**3*(15*M)**2
    if M>=2:
        J=N//2
        k,s=divmod(J,3)
        assert N==2*J and (M-1)**2<=(N-1)**2*(2*N)
        assert 9*M*M>=36*(J-k)**2*(3*k+1)>=16*J**3
        if M%2 and M-1 in rows: assert rows[M-1]==(N,T)
    if M&(M-1)==0:
        n=M.bit_length()-1
        c=m.comb(n,n//2)
        assert N<=n+(c if not n%2 else 1+2*(c//2))
        if n<len(powers): assert T==powers[n]
    S=m.cbrt(M)**2
    assert abs(float(h)-N/S)<1e-9 and abs(float(b)-T/(M*S))<1e-9
    assert 2*early<=M*m.ceil(S/8-1e-8)
    assert far<=M*(2*S+1)
    if profile:
        S=round(S)
        assert S**3==M**2
        u=[int(d)/S for d in profile]
        print("M N T h b delta_profile",M,N,T,h,b,
              max(abs(x-y) for x,y in zip(last,u)) if last else '-')
        for ti,c in zip([1,2,4,8,9],u[::4]):
            assert N<=ti*S//8+2*c*S
        last=u
print('largest mass B interval plugging in height ratio',bb(float(h)))
print('rows checked',len(rows))
assert 413**3*2>9*250**3 and 15**2*5**3>4*19**3
assert 5*F(413,250)-F(3,5)*F(19,5)<6
assert 9>2**3 and 36>3**3 and F(1,5)-F(2,27)>F(1,8)
assert [rows[x][1] for x in [2,3,4,5]]==[1,1,5,5]
assert rows[1]==(1,0)

# Direct random single firings on (x,y) without assuming any row order
def asynchronous(M):
    piles = defaultdict(int)
    events = defaultdict(int)
    queue=[]
    def deposit(site,n):
        old=piles[site]
        piles[site]+=n
        if old<2<=piles[site]: queue.append(site)
    deposit((0,0),M)
    while queue:
        i=rng.randrange(len(queue))
        x,y=site=queue[i]
        assert piles[site]>=2
        piles[site]-=2
        events[(x+y,y-x)]+=1
        if piles[site]<2:
            queue[i]=queue[-1]
            queue.pop()
        deposit((x+1,y),1)
        deposit((x,y+1),1)
    assert all(c in (0,1) for c in piles.values())
    stable={(x+y,y-x) for (x,y),v in piles.items() if v}
    return dict(events), stable

def full(M):
    N,T=rows.get(M,(0,0))
    U={}
    stable=set()
    for r in range(N+3):
        den=1<<r
        choose=1
        sq=total=0
        for i in range(r+1):
            d=2*i-r
            v=M if r==0 else U.get((r-1,d-1),0)+U.get((r-1,d+1),0)
            q,bit=divmod(v,2)
            if q: U[r,d]=q
            if bit: stable.add((r,d))
            assert (r<N or not v) and (r<N-1 or not q)
            loss=M//2*choose-q*den
            assert 0<=2*loss<=r*den
            total+=choose
            sq+=choose*d*d
            choose=choose*(r-i)//(i+1)
        assert total==den and sq==r*den
    assert len(stable)==M and sum(U.values())==T
    assert {r for r,d in U}==set(range(N-1))
    if M==4: assert stable=={(2,-2),(2,2),(3,-1),(3,1)}
    if M>=2:
        j=N//2
        assert m.comb(N,j)==2*m.comb(N-1,j)
        assert (M-1)*m.comb(N,j)<=(N-1)*(1<<N)
        assert all(N<=2*i+2*U.get((2*i,0),0) for i in range(j+3))
    if M<=128 or M in (255,511,1024):
        for _ in range(3):
            assert asynchronous(M)==(U,stable)
    # Time and space tails at several truncations, plus mesh factor.
    S=m.cbrt(M)**2
    if not M: return
    assert m.isclose(sum((1/S)*(2/m.cbrt(M))*(q/S)/2 for q in U.values()),T/(M*S),abs_tol=1e-12,rel_tol=1e-11)
    for t,R in [(1e-10,1e-5),(.125,.5),(.97,1.12),(2,8),(rng.random(),3*rng.random())]:
        assert sum(q for (r,d),q in U.items() if r<t*S)/(M*S)<=(t+1/S)/2+1e-12
        assert sum(q for (r,d),q in U.items() if abs(d)>R*m.cbrt(M))/(M*S)<=(2+1/S)/R**2+1e-12
for M in [*range(257),511,1024,4096,*rng.sample(range(257,1024),25)]: full(M)
print('small grids, asynchronous firings and tails OK')

# Induction formulas, positivity and sharp corners
C=1
for j in range(4097):
    assert C*C*(3*j+1)<=1<<(4*j)
    if j: assert C*C*4*j>=1<<(4*j)
    C,r=divmod(C*(4*j+2),j+1)
    assert not r
for j in [0,1,2,10**60,*[rand(0,10**16) for _ in range(1000)]]:
    assert 4*(j+1)**2*(3*j+1)-(2*j+1)**2*(3*j+4)==j
    assert (2*j+1)**2-4*j*(j+1)==1
    for s in range(3):
        H=3*j+s
        assert 9*(H-j)**2*(3*j+1)-4*H**3==36*j*j+9*s*(4-s)*j+s*s*(9-4*s)>=0
    a,b,c=j+rand(1,1000),j,rand(0,max(0,j-1))
    assert ((a+b)//2>(b+c)//2 if b else (b+c)//2==0)
    assert ((b+c)//2<b if b else c==0)
    d=j*rand(-1,1)
    assert (d-1)**2+(d+1)**2-2*d*d==2

# Independent integration across z first fixing t range, using z=sqrt(Q)*x
# and y=at/Q. Integral over -1<=x<=1 of 1-x^2 or (1-x^4)/2.
def integrate(poly,lo,hi):
    return sum(F(c,i+1)*(hi**(i+1)-lo**(i+1)) for i,c in enumerate(poly))
volume=integrate([1,0,-1],-1,1)/2
moment=integrate([1,0,0,0,-1],-1,1)/4
assert volume==F(2,3) and moment/volume==F(3,5)
for a in [1e-15,2,5,1e15,*[10**rng.uniform(-8,8) for _ in range(400)]]:
    M=rand(1,10**18)
    Q=(1.5*a*M)**(2/3)
    assert m.isclose(float(volume)*Q**1.5/a,M,rel_tol=1e-13)
    t,z=rng.random()*2*Q/a,rng.uniform(-2,2)*m.sqrt(Q)
    cost=a*t+z*z
    assert (rng.random()/2-.5*(cost<=Q))*(cost-Q)>=0
    j,d=rand(0,10**10),rand(-10**10,10**10)
    assert integrate([0,1],j,j+1)==j+F(1,2)
    assert integrate([0,0,1],d-1,d+1)/2==d*d+F(1,3)
print('algebra, binomial induction and packing OK')
