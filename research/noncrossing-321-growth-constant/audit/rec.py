# own recurrence. g[k][h] = completions using exactly k further labels from height h.
import sys,pickle
N=int(sys.argv[1])
# w[b][j]: noncrossing shuffles; denominator (1-x)(1-y)-x(1-x)-y(1-y)=1-2x-2y+xy+x^2+y^2, numerator (1-x)(1-y)
w=[[0]*(N+1) for _ in range(N+1)]
num={(0,0):1,(1,0):-1,(0,1):-1,(1,1):1}
for b in range(N+1):
    for j in range(N+1-b):
        f=lambda p,q: w[p][q] if p>=0 and q>=0 else 0
        w[b][j]=num.get((b,j),0)+2*f(b-1,j)+2*f(b,j-1)-f(b-1,j-1)-f(b-2,j)-f(b,j-2)
C=[[0]*(N+1) for _ in range(N+1)]
for n in range(N+1):
    C[n][0]=1
    for k in range(1,n+1): C[n][k]=C[n-1][k-1]+(C[n-1][k] if k<n else 0)
g=[[0]*(N+3) for _ in range(N+1)]
Z=[[0]*(N+3) for _ in range(N+1)]   # Z_k(h)=sum_{j>=1,s} C(j+s-1,s) g_{k-j}(h+s)
Hh=[[0]*(N+3) for _ in range(N+1)]  # sum_i g_{k-1-i}(b-i)
S=[[0]*(N+1) for _ in range(N+1)]   # S_k(j)=sum_s C(j+s-1,s) g_k(s)
g[0][0]=1
for j in range(1,N+1): S[0][j]=1
for k in range(1,N+1):
    # Z at k-1 uses g up to k-2
    if k>=2:
        q=k-1
        for h in range(q,-1,-1):
            Z[q][h]=g[q-1][h]+Z[q-1][h]+Z[q][h+1]
    for b in range(0,k):
        Hh[k][b]=g[k-1][b]+(Hh[k-1][b-1] if b>=1 else 0)
    suf=0
    D=[0]*(k+2)
    for b in range(0,k-1):
        D[b]=sum(w[b][j]*S[k-1-b-j][j] for j in range(1,k-b))
    for h in range(k,-1,-1):
        if h<k: suf+=Hh[k][h]+D[h]
        v=suf
        if h>0: v+=g[k-1][h-1]+Z[k-1][h-1]
        g[k][h]=v
    for j in range(1,N-k+1):
        S[k][j]=sum(C[j+s-1][s]*g[k][s] for s in range(0,k+1) if j+s-1<=N)
a=[g[k][0] for k in range(N+1)]
pickle.dump(a,open('a.pkl','wb'))
print(a[:17]); 
odd=[n for n in range(N+1) if a[n]&1]; print('odd at',odd)
