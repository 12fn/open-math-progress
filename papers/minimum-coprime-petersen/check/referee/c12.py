# Conjecture 12, from the printed table only. Arguments: file with the table, largest k for whole graphs, 'more' for large k
import re,random,sys
from math import gcd
txt=open(sys.argv[1]).read()
rows=re.findall(r'^\s*(\d+)\s+(\d{6})\s+(\d{6}|-)\s*$',txt,re.M)
assert [int(r[0]) for r in rows]==list(range(30))
M=[list(map(int,r[1])) for r in rows]; T=[None if r[2]=='-' else list(map(int,r[2])) for r in rows]
for i in range(30):
    assert len(set(M[i]))==6 and set(M[i])<=set(range(1,8))
    if T[i]: assert i%2==1 and len(set(T[i]))==6 and set(T[i])<=set(range(1,9))
print('odd rows without replacement',[i for i in range(1,30,2) if not T[i]])
def lab(k):
    L=[0]*(6*k)              # v = 0..3k-1, u = 3k..6k-1
    for t in range(k):
        row=M[t%30]
        if t==k-1 and T[t%30]: row=T[t%30]
        for j in range(3):
            L[t+j*k]=row[j]+7*t; L[3*k+t+j*k]=row[3+j]+7*t
    return L
def edges(n,s):
    E=set()
    for i in range(n):
        for a,b in ((i,(i+1)%n),(n+i,n+(i+s)%n),(i,n+i)): E.add((min(a,b),max(a,b)))
    return E
def test(k):
    n=3*k; E=edges(n,k); assert len(E)==9*k
    L=lab(k); assert len(set(L))==6*k and min(L)>=1
    assert max(L)==(7*k if k%2 else 7*k+1),(k,max(L))
    for a,b in E: assert gcd(L[a],L[b])==1,(k,a,b,L[a],L[b])
for k in range(2,int(sys.argv[2])+1): test(k)
print('whole graphs k = 2 to',sys.argv[2],'ok')
if 'more' in sys.argv:
  random.seed(12)
  for _ in range(25): test(random.randrange(2101,333334))
  for k in range(33000,33060): test(k)
  print('25 random k below 333334 and k = 33000 to 33059 ok')
# proof level: symbolic primes. every edge difference independent of period
def pf(x):
    x=abs(x); s=set(); p=2
    while x>1:
        while x%p==0: s.add(p); x//=p
        p+=1
    return s
cnt=0
for t in range(1,31):
    prev=[d+7*(t-1) for d in M[(t-1)%30]]
    vs=[M[t%30]]+([T[t%30]] if T[t%30] else [])
    for v in vs:
        c=[d+7*t for d in v]
        for a,b in [(0,3),(1,4),(2,5),(3,4),(4,5),(3,5)]:
            assert gcd(c[a],c[b])==1 and pf(c[a]-c[b])<={2,3,5,7} and c[a]!=c[b]; cnt+=1
        for a in range(3):
            assert gcd(c[a],prev[a])==1 and pf(c[a]-prev[a])<={2,3,5,7} and c[a]!=prev[a]; cnt+=1
    c=[d+7*t for d in vs[-1]]
    for a,q in ((0,1),(1,3),(2,2)): assert gcd(c[a],q)==1
c=M[0]
for a,b in [(0,3),(1,4),(2,5),(3,4),(4,5),(3,5)]: assert gcd(c[a],c[b])==1
print('local',cnt,'all ok')
