import numpy as np
def ev(M,deg,N):
    w,V=np.linalg.eigh(M);z=w[-1];a=np.abs(V[:,-1])/np.sqrt(2)
    S=a.sum()+(deg@a)/np.sqrt(z);y=a[0];n0=len(a);P=a.sum()
    b=0
    return np.array([N*y-S,N-S/y,N*y/S-1,n0*y-P,n0-P/y,(n0*y-P)/S])
def gram(nb,n0):
    B=np.zeros((n0,len(nb)))
    for j,s in enumerate(nb):
        for i in s:B[i,j]=1
    return B@B.T,B.sum(1)
def H(n0,n1):
    nb=[[0] for _ in range(n1)]
    for i in range(1,n0): nb[(i-1)%n1].append(i)
    return nb
def T1(n0,n1): # star-like: move one pendant opposite vertex from root to u1
    nb=[[0] for _ in range(n1-1)]
    for i in range(1,n0): nb[(i-1)%(n1-1)].append(i)
    return nb+[[1]]
def T2(n0,n1): # chain: others attached at the far vertex
    return [[0,1]]+[[0]]*(n1-2)+[list(range(1,n0))]
def sc(f,n0,n1):
    M,d=gram(f(n0,n1),n0);return ev(M,d,n0+n1)
if __name__=="__main__":
    for f in (T1,T2):
        print(f.__name__,"wins: rows n0; list of n1 where Euclid/all wins ; where part-l2,part-max,part-sum all win")
        for n0 in list(range(2,16))+[20,30,40,60]:
            r=[(n1,sc(f,n0,n1)-sc(H,n0,n1)) for n1 in range(2,2*n0+40)]
            def rng(ok):
                L=[n for n,d in r if ok(d)]
                if not L:return '-'
                return f"{L[0]}..{L[-1]}"+("" if len(L)==L[-1]-L[0]+1 else " gaps "+str(sorted(set(range(L[0],L[-1]))-set(L))))
            print(n0,'| all-l2',rng(lambda d:d[0]>1e-10),'| all-max',rng(lambda d:d[1]>1e-10),'| part all three',rng(lambda d:min(d[3:])>1e-10))
