"""Lower/upper certificates for the stable limit with beta=1/2. See proof.md section 12."""
from decimal import Decimal as D, getcontext
from math import isqrt
getcontext().prec = 90
N, Q = 512, 10**10

def atan(x):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(80))

pi = 16*atan(D(1)/5) - 4*atan(D(1)/239)
K = 131072
gamma = sum(D(1)/j for j in range(1,K+1)) - D(K).ln() - D(1)/(2*K)
def enc(x,pad):
    return max(0,int(x*Q)-pad),max(0,int(x*Q)+pad)

P,T,A,L = [],[],[],[]
for j in range(8*N+1):
    z = D(j)/N
    if j<=6*N:
        u = pi*z*z/4
        term = D(1)
        total = term
        for k in range(1,200):
            term *= -u/k
            total += term/(2*k+1)
        P.append(enc((-u).exp(),4))
        T.append(enc(1-z*total,4))
    if j==0:
        L.append(None)
        A.append((0,0))
    else:
        term = D(1)
        ein = D(0)
        for k in range(1,120):
            term *= -z/k
            ein -= term/k
        l = z.exp()*(ein-z.ln()-gamma)
        L.append(enc(l,2000))
        A.append(enc(l+z.ln()+gamma,2000))

# B lower sum. Only z<=5 is used throughout.
base = sum(P[j+1][0]*A[j][0] for j in range(5*N))//(N*Q)
coef = [int(Q*(1-pi*(D(j)/N)**2/2)) for j in range(5*N+1)]

def bounds(i,j):
    # At a=i/N, z=j/N. At the origin use [0,1].
    if not i:
        return (0,0) if j else (0,Q)
    d,r=divmod(j*N,i)
    e=d+bool(r)
    if e>6*N:  # exp(-9*pi) and integral beyond 6
        pl,ph,tl,th=0,1,0,1
    else:
        pl,ph,tl,th=P[e][0],P[d][1],T[e][0],T[d][1]
    cl,ch=coef[j]-2,coef[j]+2
    a=i*j
    low = a*pl//(N*N) + min(cl*tl,cl*th)//Q
    high = (a*ph+N*N-1)//(N*N) + (max(ch*tl,ch*th)+Q-1)//Q
    assert low<=high and low<=Q and high>=0
    return max(0,low),min(Q,high)

lo,loss=0,0
previous=[bounds(0,j) for j in range(5*N+1)]
for i in range(1,N+1):
    root = isqrt((N*N+(i-1)**2)<<80)+1  # > 2^40 sqrt(N^2+(i-1)^2)
    current=[bounds(i,j) for j in range(5*N+1)]
    for j in range(5*N):
        # Lower weight in rectangle ((i-1)/N,i/N] x (j/N,(j+1)/N]
        m = isqrt((j+1)**2*(N*N+i*i)-1)//N+1
        assert (m*N)**2 >= (j+1)**2*(N*N+i*i)
        weight = ((i-1)*j*P[j+1][0]*L[m][0]<<40)//(N*root)
        ql,qh=previous[j+1][0],current[j][1]
        assert 0<=ql<=qh<=Q
        lo += weight*max(0,Q-2*qh)
        loss += weight*min(ql,Q-qh)
    previous=current

scale=Q*Q*N*N
lower=base+lo//scale
upper=Q-loss//scale
print("B >",base,"/",Q)
print("lower correction >",lo//scale,"/",Q)
print("unavoidable loss >",loss//scale,"/",Q)
print(lower,"< 10^10 V_*(1/2) <",upper)
