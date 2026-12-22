from math import comb,log,exp
from collections import Counter
# all histories n<=6: protected-step height bound; then coefficient bounds
def hist(n):
    def rec(i,s,h,acts):
        if i>n: yield acts,h; return
        for j in range(2*i-1):
            t=s[:j]+[(i,1),(i,2)]+s[j:]; f=next(k for k,x in enumerate(t) if x); own=t[f]; t[f]=None
            yield from rec(i+1,t,h+[(f==j,j+1,next(k for k,x in enumerate(t) if x)+1,[x for x in t if x])],acts+[f==j])
    yield from rec(1,[],[],[])
for n in range(1,7):
    seqs=Counter()
    for acts,h in hist(n):
        st=[]
        for i,a in enumerate(acts):
            if a: st.append(i)
            elif st: st.pop()
        prot=set(st); hh=[];p=1
        for i in range(n):
            p=h[i][1]+1 if i in prot else p+1
            hh.append(p); assert h[i][2]<=p
        for i in prot: assert (i+1,2) in h[-1][3]
        assert all(2<=b<=a+1 for a,b in zip([1]+hh,hh))
        assert len(acts)-sum(acts)>=sum(acts)-len(prot)
        seqs[(tuple(hh),tuple(acts))]+=1
    for (hh,acts),c in seqs.items():
        assert c<=max(hh)**(sum(acts))*(2*n)**(n-sum(acts))
print('height bound ok on all histories n<=6')
def EHk(n):
    d={(0,0):1}
    for i in range(n):
        e=Counter()
        for (x,m),c in d.items():
            for y in range(1,x+2): e[(y,max(m,y))]+=c
        d=e
    H=Counter()
    for (x,m),c in d.items(): H[m+1]+=c
    assert sum(H.values())==comb(2*n,n)//(n+1)
    return H
for l in open('rows_mine.txt'):
    a=list(map(int,l.split())); n=a[0]; r=a[1:]
    H=EHk(n); C=r[n]
    for k in range(n): assert r[n-k]<=comb(n,k)*(2*n)**k*sum(c*h**k for h,c in H.items())
    F=lambda t:sum(r[n-k]*(t/n**2)**k for k in range(n))/C
    for t in(1e-4,1e-3,.01,.1,1): assert log(F(t))<=2*t+2*n*t*t+2*log(n+1)
    m=n//2;p=1
    for q in range(1,m+1):p*=(2*q-1)**2
    assert r[n-m]>=p
    if n in(10,25): print(n,'L_n(256)/n',log(F(256))/n)
print('coefficient bounds ok n<=25')
R=256;print('explicit fraction',1/(96*R*R*(1+log(48*R*R))))
