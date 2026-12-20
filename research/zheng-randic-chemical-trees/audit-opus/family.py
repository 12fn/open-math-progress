# Opus audit: explicit family graphs, own scoring; high-precision root enclosures with Decimal.
from decimal import Decimal as Dm, getcontext
import collections
getcontext().prec=60
def pw(b,t): return (Dm(b).ln()*t).exp()
def F(t): return 4*pw(2,t)+4*pw(Dm(2)/3,t)+2*pw(Dm(1)/3,t)+pw(Dm(1)/4,t)-11      # 4^t D(-t)
def mA(t): return -(pw(2,t)+2*pw(Dm(2)/3,t)+pw(Dm(1)/3,t)-pw(Dm(1)/2,t)-3)       # 4^t Z(-t)
def bis(f,lo,hi):
    lo,hi=Dm(lo),Dm(hi); flo=f(lo)
    for _ in range(190):
        m=(lo+hi)/2
        if (f(m)>0)==(flo>0): lo=m
        else: hi=m
    return lo,hi
r=bis(F,'0.7','0.85')[0]; a1=bis(mA,'0.7','0.76')[0]
print('beta=-r =',-r); print('alpha1 =',-a1)
print('Z(beta)*4^r = -A(r) =',mA(r),' (negative => Z(beta)<0)')
lo,hi=Dm('-0.792629739681396491'),Dm('-0.792629739681396490')
print('F at claimed enclosure t=-hi,-lo:',F(-hi),F(-lo))
lo,hi=Dm('-0.747061901846804972'),Dm('-0.747061901846804971')
print('Z*4^t at claimed alpha1 enclosure:',mA(-hi),mA(-lo))
# negative roots of D uniqueness: scan x in [-30,0)
D=lambda x: 4*2**x-11*4**x+4*6**x+2*12**x+16**x
sg=[(x/1000,D(x/1000)>0) for x in range(-30000,0)]
print('sign changes of D on [-30,0):',[sg[i][0] for i in range(1,len(sg)) if sg[i][1]!=sg[i-1][1]])
Z=lambda x: 3*4**x+8**x-2**x-2*6**x-12**x
sg=[(x/1000,Z(x/1000)>0) for x in range(-30000,0)]
print('sign changes of Z on [-30,0):',[sg[i][0] for i in range(1,len(sg)) if sg[i][1]!=sg[i-1][1]])
# explicit family
def build(j,m):
    E=[];nid=[0]
    def new(): nid[0]+=1; return nid[0]-1
    def arm(par): a=new();b=new();E.append((par,a));E.append((a,b))
    def fork(par): c=new();E.append((par,c));arm(c);arm(c);return c
    root=new(); prev=root
    for _ in range(m+1): x=new();E.append((prev,x));prev=x   # the 'two' plus m padding twos
    # chain of j fours; innermost four gets the initial fork
    for i in range(j):
        f=new();E.append((prev,f));fork(f);fork(f);prev=f
    fork(prev)
    return nid[0],E
def Hx(n,E,t):
    d=collections.Counter()
    for a,b in E: d[a]+=1;d[b]+=1
    assert len(E)==n-1 and max(d.values())<=4
    # connectivity
    adj=collections.defaultdict(list)
    for a,b in E: adj[a].append(b);adj[b].append(a)
    seen={0};st=[0]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y);st.append(y)
    assert len(seen)==n
    R=sum((d[a]*d[b])**(-t) for a,b in E); Rp=2*2**(-t)+(n-3)*4**(-t)
    return n,(R-Rp)*4**t, sorted(collections.Counter(d[a]*d[b] for a,b in E).items())
n,h,prof=Hx(*build(10,0),0.8); print('j=10,m=0: n',n,'H(0.8)',h,'profile',prof)
rf=float(r)
for j in [1,2,5,10,30,100,1000]:
    n,E=build(j,0)
    f=lambda t: Hx(n,E,t)[1]
    lo,hi=rf,1.5
    for _ in range(60):
        mid=(lo+hi)/2
        if f(mid)>0: hi=mid
        else: lo=mid
    print('j',j,'n',n,'crossing t=%.12f'%hi,'t-r=%.3e'%(hi-rf),'H(r)=%.3e'%f(rf))
