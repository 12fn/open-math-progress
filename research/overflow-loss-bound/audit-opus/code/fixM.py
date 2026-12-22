from math import *
Mx=3000
B={} # est[N][G]
def row(N):
    A=float(N);o=[]
    for G in range(1,Mx//N+1):
        w=1.;s=1.;t=0.
        for i in range(1,N+1):
            w*=(N-i+1)/A;s+=w;t+=i*w
            if w<1e-18*s:break
        d=t/s;o.append(d/N);A+=d
    return o
est={N:row(N) for N in range(1,Mx+1)}
bad=[];bad2=[]
for M in range(2,Mx+1):
    l=[(1/est[N][M//N-1],N) for N in range(1,M+1) if M%N==0]
    m=max(l)
    if m[1]!=1 : bad.append((M,m))
    # N=1 strictly beats second?
    if M>2 and l[0][0]<=l[1][0]*(1+1e-13): bad2.append(M)
    if any(l[i][0]<l[i+1][0]*(1-1e-13) for i in range(len(l)-2)): bad.append(('nonmono',M))
print('N=1 not max:',[b for b in bad if b[0]!='nonmono'][:10],'ties',bad2[:10],'not decreasing in N along divisors G>=2..',[b for b in bad if b[0]=='nonmono'][:10],len(bad))
