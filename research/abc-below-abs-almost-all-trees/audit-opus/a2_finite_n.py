"""Mean of Theta over free unlabelled trees by exact-size recursion (no singularity analysis), quad floats,
validated by brute.json; then Richardson extrapolation of EΘ(n+1)-EΘ(n).
Labelled: exact closed count of labelled trees with an edge of degrees (i,j) (contraction), cap none; cap 4 via planted EGF."""
import numpy as np, json, sys
F=np.longdouble
print('longdouble eps',np.finfo(F).eps)
def f(i,j): return np.sqrt(F(i+j-2)/F(i*j))-np.sqrt(F(i+j-2)/F(i+j))
def conv(a,b,N): return np.array([np.dot(a[:n+1],b[n::-1]) for n in range(N+1)],dtype=F)
def run(cap,N,DM,scale):
    d=min(cap or DM,DM)
    w=np.array([[f(i,j) if i and j and i+j>1 else F(0) for j in range(d+1)] for i in range(d+1)],dtype=F)
    # coefficients scaled by scale^n. arrays R[i][n]; build size by size by coefficients of E_r = [z^r] exp(...)
    R=np.zeros((d+2,N+1),dtype=F); P=np.zeros(N+1,dtype=F)
    # e[r][n]=[z^r x^n]E ; r e_r(x)=sum_h e_{r-h}(x) P(x^h).
    e=np.zeros((d+1,N+1),dtype=F); e[0][0]=1
    sc=[F(scale)**k for k in range(N+1)]
    # P(x^h) scaled: coefficient at n=h m : p_m = Pscaled[m]/scale^m * scale^{hm}
    PH=np.zeros((d+1,N+1),dtype=F)
    for n in range(0,N):
        # e_r at order n requires P up to n
        if n>=1:
            for r in range(1,min(d,n)+1):
                s=F(0)
                for h in range(1,r+1):
                    s+=np.dot(e[r-h][n::-1][1:],PH[h][1:n+1])
                e[r][n]=s/r
        for i in range(1,d+1): R[i][n+1]=e[i-1][n]*scale
        P[n+1]=R[1:d+1,n+1].sum()
        for h in range(1,d+1):
            if h*(n+1)<=N: PH[h][h*(n+1)]=P[n+1]*sc[(h-1)*(n+1)]
    for r in range(1,d+1): # finish order N not needed
        pass
    V=np.zeros((d+2,N+1),dtype=F) # V[k]=x e_{k-1}, k<=d+1
    for k in range(1,d+2): V[k][1:]=e[k-1][:-1]*scale
    def power(a,h):
        b=np.zeros(N+1,dtype=F)
        for m in range(1,N//h+1): b[h*m]=a[m]*sc[(h-1)*m]
        return b
    RH={h:np.array([power(R[j],h) if j else np.zeros(N+1,dtype=F) for j in range(d+1)]) for h in range(1,d+1)}
    WR={h:w@RH[h] for h in RH}  # WR[h][i]=sum_j w(i,j)R_j(x^h)
    # planted derivative B total per degree, order by order
    B=np.zeros((d+1,N+1),dtype=F); Bt=np.zeros(N+1,dtype=F); BH=np.zeros((d+1,N+1),dtype=F)
    U=np.zeros((d+1,N+1),dtype=F)
    for h in range(1,d+1): U[h]=0
    for n in range(1,N+1):
        for i in range(2,d+1):
            s=F(0)
            for h in range(1,i):
                s+=np.dot(V[i-h][1:n][::-1],(WR[h][i]+BH[h])[1:n])
            B[i][n]=s
        Bt[n]=B[:,n].sum()
        for h in range(1,d+1):
            if h*n<=N: BH[h][h*n]=Bt[n]*sc[(h-1)*n]
    # free
    T=V[1:d+2].sum(axis=0)*1
    T=sum(V[k] for k in range(1,d+2))
    S=np.zeros(N+1,dtype=F)
    for i in range(1,d+1):
        for h in range(1,i+1):
            S+=conv(V[i+1-h],WR[h][i]+BH[h],N)
    T=T-conv(P,P,N)/2+PH[2]/2
    q=np.zeros(N+1,dtype=F)
    for i in range(1,d+1): q+=conv(R[i],WR[1][i],N)
    S+=-q/2-conv(Bt,P,N)
    for i in range(1,d+1): S+=w[i,i]*RH[2][i]/2
    S+=BH[2]
    return T,S,sc
def richardson(n0,vals,p0):
    # vals[k] at n0+k with error series n^-p0, n^-(p0+1)...; solve linear system
    import mpmath as mp
    mp.mp.dps=40
    m=len(vals); st=[n0+k for k in vals]; 
    A=mp.matrix(m,m); b=mp.matrix(m,1)
    for r,k in enumerate(vals):
        b[r]=mp.mpf(str(vals[k])); A[r,0]=1
        for c in range(1,m): A[r,c]=mp.mpf(100)**(p0+c-1)/mp.mpf(n0+k)**(p0+c-1)
    return mp.lu_solve(A,b)[0]
if __name__=='__main__':
    br=json.load(open('brute.json'))
    for cap,sc in ((None,0.33832185689920769),(4,0.355181742314377)):
        N=int(sys.argv[1]);DM=min(N,34) if cap is None else 4
        T,S,scp=run(cap,N,DM,sc)
        for n in range(3,17):
            if str(n) in br:
                t=T[n]/scp[n]; s=S[n]/scp[n]; b=br[str(n)]
                bt,bs=(b['T'],b['sum']) if cap is None else (b['T4'],b['sum4'])
                ok=abs(t-bt)<1e-9 and abs(s-bs)<1e-7
                if not ok: print('MISMATCH',n,t,bt,s,bs)
        print('brute agreement checked')
        E=S[1:]/T[1:]; mean=lambda n:E[n-1]
        for m in (5,7,9):
            n0=N-1-m*8
            vals={8*k:mean(n0+8*k+1)-mean(n0+8*k) for k in range(m)}
            print('cap',cap,'terms',m,'mu ~',richardson(n0,vals,2))
