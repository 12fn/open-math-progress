# Independent recomputation of Michel's d1 = l - s (eq. (1), zero padding) for each grid.
import sys
printed={13:52,14:56,15:62,17:84,19:96}
def Q(G):
    n=len(G); assert all(len(r)==n for r in G)
    R=[[int(ch) for ch in r] for r in G]
    l=sum(map(sum,R)); best=-1; arg=[]
    for t1 in range(-(n-1),n):
        for t2 in range(-(n-1),n):
            if t1==0 and t2==0: continue
            A=0
            for i in range(n):
                ii=i+t1
                if not 0<=ii<n: continue
                for j in range(n):
                    jj=j+t2
                    if 0<=jj<n: A+=R[i][j]*R[ii][jj]
            if A>best: best=A; arg=[(t1,t2)]
            elif A==best: arg.append((t1,t2))
    sym=all(R[i][j]==R[j][i] for i in range(n) for j in range(n))
    return n,l,best,l-best,len(arg),sym
d='../certificates/'
for f in ['13','14','15','17','19','ex52']:
    G=[ln.strip() for ln in open(d+f+'.grid') if ln.strip()]
    n,l,s,q,m,sym=Q(G)
    print(f, "n=%d weight=%d s=%d Q=%d mult=%d transpose_sym=%s printed=%s strict=%s"%(n,l,s,q,m,sym,printed.get(n),(q>printed[n]) if n in printed else '-'))
