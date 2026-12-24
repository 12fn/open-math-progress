"""Proposition 16, the bound for L >= 4 (0.22 %), and a gain above 0.26 % for five sites, exact (python-flint). A pulse (k,a) lets bond k ring at least once with probability u = a/1000,
which is the mass m = -log(1-u). The current per period is exact. The averaged current is bounded from above: it is monotone in the rates, and the masses are rounded up (interval arithmetic of mpmath)."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
from flint import fmpq,fmpq_mat
from mpmath import iv,mp
import itertools
P={4:[(4,51),(4,27),(4,54),(2,449),(3,53),(2,409),(4,148),(0,58),(3,63),(2,749),(4,88),(0,281),(1,43),(2,255),(4,252),(0,88),(1,37),(0,102),(2,305),(1,35),(2,332),(4,57),(0,110),(1,36),(2,323),(0,107),(1,38),(2,263),(0,90),(1,43),(2,748),(3,63),(4,145),(2,398),(3,51),(4,41)],
5:[(5,169),(3,875),(5,253),(2,873),(0,130),(1,94),(2,772),(0,326),(1,85),(2,771),(0,326),(1,94),(2,874),(0,202),(3,875),(4,48),(5,44),(4,50),(5,39),(3,768),(5,272),(4,84),(5,71),(3,767),(5,244),(4,48),(5,23),(0,160),(5,23),(4,49)]}
BOUND={4:fmpq(22,10000),5:fmpq(26,10000)};PRINTED={4:2.23398e-3,5:2.69312e-3}
def mats(L):
    S=list(itertools.product((0,1),repeat=L));I={s:i for i,s in enumerate(S)};Q=[]
    for k in range(L+1):
        l=[]
        for s in S:
            if (k==0 or s[k-1]) and (k==L or not s[k]):
                t=list(s)
                if k:t[k-1]=0
                if k<L:t[k]=1
                l.append((I[s],I[tuple(t)]))
        Q.append(l)
    return len(S),Q
def stat(n,M): # M x=0, sum x=1
    B=fmpq_mat(n,n);b=fmpq_mat(n,1)
    for i in range(n):
        for j in range(n):B[i,j]=M[i][j] if i else fmpq(1)
    b[0,0]=fmpq(1);x=B.solve(b);x=[x[i,0] for i in range(n)]
    assert min(x)>0 and all(sum((M[i][j]*x[j] for j in range(n)),fmpq(0))==0 for i in range(n));return x
if __name__=='__main__':
    for L,pr in P.items():
        n,Q=mats(L)
        def pulse(x,k,u):
            y=list(x);f=fmpq(0)
            for a,b in Q[k]:d=u*x[a];y[a]-=d;y[b]+=d;f+=d
            return y,f
        cols=[]
        for j in range(n):
            x=[fmpq(int(i==j)) for i in range(n)]
            for k,a in pr:x,_=pulse(x,k,fmpq(a,1000))
            cols.append(x)
        x=stat(n,[[cols[j][i]-(1 if i==j else 0) for j in range(n)] for i in range(n)]);y=x;N=[fmpq(0)]*(L+1)
        for k,a in pr:y,f=pulse(y,k,fmpq(a,1000));N[k]+=f
        assert y==x and len(set(N))==1
        iv.dps=40;up=[]
        for k in range(L+1):
            s=sum((-iv.log(iv.mpf(1000-a)/1000) for b,a in pr if b==k),iv.mpf(0));z=int(mp.mpf(s._mpi_[1])*10**15)+2;assert s*10**15<z;up.append(fmpq(z,10**15))
        A=[[fmpq(0)]*n for _ in range(n)]
        for k in range(L+1):
            for a,b in Q[k]:A[b][a]+=up[k];A[a][a]-=up[k]
        p=stat(n,A);J=up[0]*sum((p[a] for a,_ in Q[0]),fmpq(0));g=N[0]/J-1
        fl=lambda q:float(int((q*10**15).p//(q*10**15).q))/1e15
        print('%d sites, %d pulses: current per period %.9f, at the averaged rates at most %.9f, gain at least %.5e'%(L,len(pr),fl(N[0]),fl(J),fl(g)));assert g>BOUND[L] and abs(fl(g)-PRINTED[L])<1e-7,'gain of a pulse schedule'
    print('CHECK PASSED')
