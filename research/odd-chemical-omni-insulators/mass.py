from fractions import Fraction as Q
from math import prod, factorial
import subprocess,sys
N=int(sys.argv[1])
if N not in range(2,21,2):raise ValueError()
J=range(N+1)
def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in J]
allp=[Q(prod(range(1,3*n,2)),factorial(n)) if n%2==0 else Q(0) for n in J]
C=[Q(0)]*(N+1)
R=C.copy()
for n in range(1,N+1):
    C[n]=allp[n]-sum(i*C[i]*allp[n-i] for i in range(1,n))/Q(n)
    if n%2:R[n]=Q(prod(range(1,3*n+1,2)),factorial(n))-mul(R,allp)[n]
T=[Q(0)]+[6*r for r in R[:-1]]
H=[Q(1)]+[Q(0)]*N
for i in range(1,N+1):H[i]=mul(H,T)[i]
rr=mul(R,R)
rem=[(3*i*C[i]-rr[i]-H[i])/2 for i in J]
for n in range(2,N+1,2):
    with open('k'+str(n)) as f:
        s=subprocess.check_output(['./cover',str(n)],stdin=f,text=True)
    pairs=[tuple(map(int,r.split())) for r in s.splitlines()]
    b=sum(Q(t,a) for a,t in pairs)*6**n
    m=3*n//2
    if b*m!=rem[n]:raise ValueError((n,b*m,rem[n]))
    print(n,sum(t for a,t in pairs),b*factorial(n),flush=True)
    p=H
    for _ in range(m):p=mul(p,H)
    for j in range(n,N+1):rem[j]-=m*b*p[j-n]
