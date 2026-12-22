# Referee program: numerical attack in high precision. s = alpha.
# The bound tested for s <= 2 is an earlier, weaker or equal form (s^n, 4^-k, lambda^k); repairs.py tests the present one.
from mpmath import mp,mpf,findroot
import random
mp.dps=60; random.seed(19)
def T(a,x,s): return mp.exp(-s*mp.log(a+x))
def J(d,s):
    lo,hi=mpf(0),mpf(1)
    for a in reversed(d): lo,hi=T(a,hi,s),T(a,lo,s)
    return lo,hi
s0=findroot(lambda s:(s+1)*mp.log(s-1)-s*mp.log(s),4.14)
lam=lambda s:mp.exp((s-1)/s*((s+1)*mp.log(s-1)-s*mp.log(s)))
def bound(s,n):
    k=n//2
    if abs(s-s0)<mpf(10)**-50: return (1+mpf(k)/15)**(-mpf(1)/2)
    if s<1: return s**n
    if s==1: return mpf(4)**-k
    return lam(s)**k
def seqs(n):
    yield 'ones',[1]*n
    yield '2 first',[2]+[1]*(n-1)
    yield '2 last',[1]*(n-1)+[2]
    yield 'sparse2',[2 if (i+1)&i==0 else 1 for i in range(n)]
    yield '1,big',[1 if i%2 else 10**6 for i in range(n)]
    yield 'fast',[min(2**i,2**200) for i in range(n)]
    yield 'doubleexp',[2**(2**min(i,10)) for i in range(n)]
    for r in range(6): yield 'rnd12',[random.choice([1,1,1,1,2]) for _ in range(n)]
    for r in range(4): yield 'rndgeo',[1+int(random.expovariate(.7)) for _ in range(n)]
print('--- bound of Prop 3: worst ratio |J_n|/bound')
for s in [mpf('0.001'),mpf('.05'),mpf('.5'),mpf('.999'),mpf(1),mpf('1.001'),mpf('1.5'),mpf(2),mpf(3),mpf(4),s0-mpf('1e-3'),s0-mpf('1e-9'),s0]:
    w=(mpf(0),'')
    for n in (1,2,3,4,5,8,13,30,61,200):
        if n>60 and s<mpf('.1'): continue
        for nm,d in seqs(n):
            lo,hi=J(d,s); r=(hi-lo)/bound(s,n); w=max(w,(r,nm+' n=%d'%n))
    print(mp.nstr(s,14),mp.nstr(w[0],8),w[1], 'VIOLATION' if w[0]>1+mpf(10)**-20 else 'ok')
print('--- end point: |J_n| sqrt(n) for ones and adversary (greedy maximal a in reals [1,3])')
mp.dps=30
for n in (100,1000,10000):
    lo,hi=J([1]*n,s0); print(n,mp.nstr((hi-lo)*mp.sqrt(n),8))
# greedy/real-digit adversary: choose innermost-out b maximising the length after two steps
def adv(k):
    lo,hi=mpf(0),mpf(1)
    for _ in range(k):
        best=max(((lambda a,b:(T(a,T(b,hi,s0),s0)-T(a,T(b,lo,s0),s0),a,b))(1,1+mpf(j)/40) for j in range(60)),key=lambda t:t[0])
        b=best[2]; lo,hi=T(1,T(b,lo,s0),s0),T(1,T(b,hi,s0),s0)
    return hi-lo
for k in (5,50,300): print('real-digit greedy k=',k,mp.nstr(adv(k),8),'bound',mp.nstr((1+mpf(k)/15)**-.5,8))
print('--- Theorem B')
mp.dps=80
for s in [s0+mpf('1e-6'),s0+mpf('1e-3'),mpf('4.2'),mpf(5),mpf(10),mpf(60)]:
    lo,hi=mpf(0),mpf(1)
    G=lambda x:T(1,T(1,x,s),s)
    z=1/(s-1)
    w=findroot(lambda x:T(1,x,s)-x,float(z)*1.0 if s<6 else .2)
    # u by bisection on phi in [0,p): use iteration then Newton
    x=mpf(0)
    for _ in range(3000): x=G(x)
    u=findroot(lambda x:G(x)-x,x) if s<20 else x; v=T(1,u,s); D=lambda y:s*s*(y+y**(1-s))**(-(s+1))
    y0=(s-1)**(1/s); mu=D(1+u)
    ok=(u<w<v) and u<y0-1<v and abs(D(1+v)-mu)<mpf(10)**-30 and mu<1 and abs(G(u)-u)<mpf(10)**-60 and T(1,1,s)<=u
    # adversarial sup of D over 1+A,1+B,[2,inf)
    sup=max([D(1+u*i/200) for i in range(201)]+[D(1+v+(1-v)*i/200) for i in range(201)]+[D(2+mpf(i)/50) for i in range(400)])
    wr=mpf(0)
    for m in (1,2,3,4,5,10,51,200):
        for ex in (0,1,7):
            for a in (2,3,50):
              for pre in ([1]*(m-1),[random.choice([1,1,1,2]) for _ in range(m-1)]):
                lo,hi=J(pre+[a]+[1]*ex,s); wr=max(wr,(hi-lo)/mu**((m-1)//2))
    print('s=',mp.nstr(s,10),'u,w,v',mp.nstr(u,8),mp.nstr(w,8),mp.nstr(v,8),'mu',mp.nstr(mu,10),'Lemma5',ok,'sup D/mu',mp.nstr(sup/mu,12),'Prop8 worst',mp.nstr(wr,6))
print('--- sparse 2s at s=5, 2 at places 10,100,1000,4000: spread of V_n for n>=m')
s=mpf(5); d=[2 if i in(10,100,1000,4000) else 1 for i in range(1,4200)]
def V(n):
    x=mpf(0)
    for a in reversed(d[:n]): x=T(a,x,s)
    return x
for m in (9,10,99,100,101,999,1000,1001):
    vs=[V(n) for n in (m,m+1,m+2,m+3,m+50,m+51)]; print(m,mp.nstr(max(vs)-min(vs),5))
print('--- expansions: E(x) near ends of the plateau, s=5; Martin p.10 numbers')
def E(x,s,n):
    r=[]
    for _ in range(n):
        a=int(mp.floor(x)); r.append(a); f=x-a
        if f==0: break
        x=mp.exp(-mp.log(f)/s)
    return r
x=mpf(0)
for _ in range(400): x=T(1,T(1,x,s),s)
u=x;v=T(1,u,s); print('1+u,1+v',mp.nstr(1+u,9),mp.nstr(1+v,9))
for nm,x in (('u-1e-9',u-mpf('1e-9')),('u+',u+mpf('1e-9')),('mid',(u+v)/2),('v-',v-mpf('1e-9')),('v+',v+mpf('1e-9'))): 
    e=E(1+x,s,120); print(nm,'all ones' if set(e)=={1} else ('first non-1 at %d'%next(i for i,a in enumerate(e) if a!=1)))
# x-> alpha: 7^(1/5) in plateau: threshold where 1+v(alpha)=7^(1/5): T(1,T(1,z))=z with z=7^(1/5)-1
z=mpf(7)**(mpf(1)/5)-1; print('threshold for 7^(1/5):',mp.nstr(findroot(lambda s:T(1,T(1,z,s),s)-z,4.26),8))
# round trip E(V(c))=c random, small and large s
mp.dps=400; bad=0;tot=0
for s in (mpf('.05'),mpf('.3'),mpf(1),mpf(3),s0,mpf(5),mpf(30)):
    for _ in range(30):
        c=[random.randint(-3,3)]+[random.choice([1,1,2,3,9]) for _ in range(12)]+[random.choice([2,3,17])]
        x=mpf(0)
        for a in reversed(c[1:]): x=T(a,x,s)
        e=E(c[0]+x,s,13); tot+=1; bad+= e!=c[:13]
print('round trip failures',bad,'of',tot)
