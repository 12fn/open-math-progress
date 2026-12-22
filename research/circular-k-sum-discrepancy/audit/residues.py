# Written by the referee.
from windows import *
rows={}
for l in open('../affine.out'):
    b,k,r,g,m=map(int,l.split()); rows[k,r]=(b,g,m)
need={(k,r) for b in (2,3,4) for k in range(2*b+1,6*b,2) if gcd(b,k)==1 for r in range(1,2*k) if b*r%k in (1,k-1)}
assert need==set(rows)
def P_(n,k):
    a=n//k; A=list(range(0,3*a,3))+list(range(3*a,n,2));S=set(A);return A+[x for x in range(n-1,-1,-1) if x not in S]
MM=int(sys.argv[1]); worst=0
for (k,r),(b,g,m0) in sorted(rows.items()):
    pk=0
    for m in range(1,MM+1):
        n=2*k*m+r; assert inv(n,k)==b; t=inv(k,n); P=P_(n,k); D=disc2([1+P[i*t%n] for i in range(n)],k)
        assert D<=B2(n,k)+g; pk=max(pk,D-B2(n,k))
    assert pk==g
    if r%2==0: assert g<=2
    elif k%(2*b)==1: assert g==0
print('affine rows',len(rows),'checked for m up to',MM)
# coverage of the statement through the lifting lemma: every pair with b<=4
bad=0;c=0
for n,k in pairs(400):
    b=inv(n,k)
    if k%2 and 2<=b<=4 and (n%2==0 or k%(2*b)==1):
        t=inv(k,n);n0,k0=n,k
        while n0>6*t:n0-=4*t;k0-=4*b
        assert 2*t<n0<=6*t and 2*b<k0<6*b and (k0,n0%(2*k0)) in rows and n0>2*k0 and inv(n0,k0)==b and inv(k0,n0)==t; c+=1
print('reductions OK',c)
