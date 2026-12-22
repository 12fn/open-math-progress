# Written by the referee.
from windows import *
rows=[list(map(int,l.replace(',',' ').split())) for l in open('../seeds.txt') if l.strip() and not l.startswith('#')]
need={(n,t) for t in range(2,17) for n in range(2*t+1,6*t+1) if gcd(n,t)==1}
got={(r[0],r[1]) for r in rows}; print('rows',len(rows),'complete',need==got, 'distinct',len(got)==len(rows))
exc=[];cnt=[0,0]
for r in rows:
    n,t,d=r[0],r[1],r[2:]; assert len(d)==n
    k=inv(t,n); b=inv(n,k); assert inv(k,n)==t and 2<=k<n/2
    for L in range(4):
        p=word_to_perm(d,n,t); D=disc2(p,k); assert D==max(map(abs,d)); 
        assert disc2(p,n-k)==D
        e=D-B2(n,k); assert e in (0,2)
        if L==0:
            cnt[n%2]+=1; e0=e
            if e: exc.append((n,k,t,b,D/2))
        assert e==e0 and inv(n,k)==b
        d,n2=lift(d,n,t); n,k=n2,k+4*b; assert inv(k,n)==t and 2*k<n
print('odd,even',cnt[1],cnt[0],'exceptions',exc,'lifts 1..3 of every row OK')
