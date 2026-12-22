from bounds import *
# relaxed bound restricted to codes whose first occupied level is s, spans <=4 levels (paper Thm 5.2)
def LBs(N):
    out={}
    for s in range(1,hh(N)+1):
        b=inf
        for a in range(1,min(N,2**(s-1))+1):
            if a==N: b=min(b,s*N); continue
            f=free(a,s)
            if f>0: b=min(b,s*N+cF(3,min(f,2*N),N-a))
        out[s]=b
    return out
if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:3])
    for N in range(lo,hi+1):
        L=LBs(N); t=two(N); print(N,'two',t,'relax',min(L.values()),{s:v for s,v in L.items() if v<t[0]},flush=True)
