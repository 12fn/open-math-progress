# exact power series mod x^N, from the combinatorial definitions (not the closed forms)
N=60
def mul(a,b):
    c=[0]*N
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                if i+j>=N: break
                c[i+j]+=u*v
    return c
def add(*a): return [sum(t) for t in zip(*a)]
def sh(a,k): return [0]*k+a[:N-k]
def inv(a):
    b=[0]*N; b[0]=1
    for n in range(1,N): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
one=[1]+[0]*(N-1)
# Smirnov counts directly
e=[0]*N;f=[0]*N;e[1]=1
for m in range(2,N): e[m]=2*f[m-1]; f[m]=e[m-1]+f[m-1]
C=[2*(e[m]+f[m]) for m in range(N)]
C0=[(1 if m==0 else 0)+e[m]+3*f[m] for m in range(N)]
U=add(sh(one,2),sh(C,3)); D=sh(C0,3)
# tenure: T = 1+2Y+DT, Y = x(1+Y+DT) -> iterate
T=one[:];Y=[0]*N
for _ in range(N+2):
    DT=mul(D,T); Y=sh(add(one,Y,DT),1); T=add(one,Y,Y,DT)
T0=[t-y for t,y in zip(T,Y)]
Phi=add(sh(U,1),sh(one,2),sh(C,3))
tot=sh(mul(mul(T0,Phi),inv([o-u for o,u in zip(one,mul(U,T))])),1)
fib=[0,1]
while len(fib)<2*N: fib.append(fib[-1]+fib[-2])
for n in range(3,N):
    w=tot[n]-(1 if n==3 else 0)-(1 if n>=5 and n%2 else 0)
    assert w==fib[2*n-5]-(n%2),n
# closed form x^4(2-2x+x^2)/((1-x^2)(1-3x+x^2))
den=mul([1,0,-1]+[0]*(N-3),[1,-3,1]+[0]*(N-3))
cf=mul(sh([2,-2,1]+[0]*(N-3),4),inv(den))
for n in range(3,N): assert cf[n]==fib[2*n-5]-(n%2)
print("series ok",[tot[n] for n in range(3,10)])
