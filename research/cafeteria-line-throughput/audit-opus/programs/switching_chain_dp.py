from fractions import Fraction as F
def run(M):
    st={(b,g):i for i,(b,g) in enumerate((b,g) for b in range(M) for g in range(M))}
    n=len(st);W=[{} for _ in range(n)]
    for (b,g),i in st.items():
        w=W[i]; w[st[b,min(M-1,g+M)]]=0
        for a in range(M):
            p=max(0,b-a-g)
            for c in range(M):
                for r in ([0] if a==c else range(abs(a-c),M)):
                    D=0 if a==c else (r if a>c else r-(c-a))
                    for k in range(1 if a==c else 2,r+2):
                        L=k+D
                        if p+L<=M:
                            j=st[c,M-p-L]
                            if w.get(j,-1)<k: w[j]=k
    D=[[0]*n]
    for _ in range(n):
        a=D[-1];x=[-10**6]*n
        for i in range(n):
            ai=a[i]
            for j,k in W[i].items():
                if ai+k>x[j]:x[j]=ai+k
        D.append(x)
    return max(min(F(D[n][v]-D[k][v],n-k) for k in range(n)) for v in range(n) if D[n][v]>=0)
for M in range(1,17):
    v=run(M);print(M,v,"2M/3",F(2*M,3),"(2M+1)/3",F(2*M+1,3),flush=True)
