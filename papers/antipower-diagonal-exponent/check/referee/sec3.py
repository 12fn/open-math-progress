# The structure used in Section 5 (marks, copies, labels, gcd classes and their count) on random words made of
# periodic pieces, with g = L/8. usage: sec3.py seed trials
import random,sys
from math import gcd
from collections import defaultdict
random.seed(int(sys.argv[1])); T=int(sys.argv[2])
def lp(s):  # least period
    f=[0]*(len(s)); k=0
    for i in range(1,len(s)):
        while k and s[i]!=s[k]: k=f[k-1]
        if s[i]==s[k]: k+=1
        f[i]=k
    return len(s)-f[-1]
st=defaultdict(int); worst=0
for trial in range(T):
    r=random.choice([3,4,5,6,8,10]); L=random.choice([64,80,96,120,160,200,240]); g=L//8
    n=r*(L+2*g); al=random.choice(['01','012'])
    pats=[]
    for _ in range(random.choice([1,1,2,3])):
        p=random.choice([1,2,3,4,6,8,9,10,12,15,16,20,24,30,40,60]); pats.append(''.join(random.choice(al) for _ in range(p)))
    s=''
    while len(s)<n:
        P=random.choice(pats); ln=random.randint(L//2,random.choice([2,4,8])*L); a=random.randrange(len(P))
        s+=(P[a:]+P*(ln//len(P)+2))[:ln]
        if random.random()<.5: s+=''.join(random.choice(al) for _ in range(random.randint(0,g)))
    s=s[:n]
    marks=range(0,n-L+1,g); per={t:lp(s[t:t+L]) for t in marks}
    core={x:lp(s[x+g:x+L]) for x in marks}
    assert len(marks)<=4*r*8
    groups=defaultdict(list)
    for b in range(L+g+1,L+2*g+1):
        assert r*b<=n
        bl=[s[i*b:(i+1)*b] for i in range(r)]
        for i in range(r):
            for i2 in range(i+1,r):
                if bl[i]!=bl[i2]: continue
                j=i2-i; t=-(-(i*b)//g)*g; u=t+j*b; vv=g*(u//g)
                assert i*b<=t and t+L<=(i+1)*b and s[t:t+L]==s[u:u+L] and u+L<=n
                assert vv in core and t in core
                groups[t,vv].append((b,j,u)); st['eq']+=1
    for (t,vv),lst in groups.items():
        p=per[t]
        if 4*p>L:
            assert len({u for _,_,u in lst})==1; st['largeperiod groups']+=1; continue
        assert core[t]==p==core[vv]; A=vv-t; assert A>=L and A<=2*r*L
        assert len({(u-t)%p for _,_,u in lst})==1
        a=(lst[0][2]-t)%p; J=A/L; W=defaultdict(set)
        for b,j,u in lst:
            assert A<=j*b<A+g and J/2<=j<=2*J
            d=gcd(b,p); assert a%d==0
            H=gcd(a//d,p//d); assert gcd(j,p//d)==H
            W[d].add(b)
        for d,S in W.items():
            H=gcd(a//d,p//d); bd=2*J/H+4*g/p; assert len(S)<=bd,(len(S),bd); worst=max(worst,len(S)/bd); st['gcd classes']+=1
        st['smallperiod groups']+=1
print(dict(st),'largest count relative to the bound 2J/f+4g/p:',round(worst,3))
