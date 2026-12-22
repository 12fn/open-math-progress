"""Audit: implement both Hoshino recursions from the paper text, seed with S8,S10,S12, validate from the definition
(mincost.check: identity (1), excess identity, T bounds), and test D_n<=2D_k+nu and D<7n^2/4. usage: recursion.py certdir maxn"""
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0]); from mincost import check
S={n:[list(map(int,l.split())) for l in open(f'{sys.argv[1]}/S{n}.txt')] for n in(8,10,12)}
def step(A,k,odd):       # odd: n=2k-2
    q=k-1 if odd else k; u=k-2 if odd else k; C=[[] for _ in range(2*q)]
    def blk(sg):
        for s in range(1,u+1):
            for i in range(q):
                j=(s+i)%q if odd else (s+i-1)%q; o=sg*(1 if s%2 else -1)*(-1 if odd else 1)
                C[i].append(o*(q+j+1));C[q+j].append(-o*(i+1))
    def imp(a,b):
        for s in range(a,b):
            for i in range(q):
                v=A[i][s];w=abs(v);o=1 if v>0 else -1
                if odd and w==k: C[i].append(o*(q+i+1));C[q+i].append(-o*(i+1))
                else: C[i].append(v);C[q+i].append((-o if odd else o)*(q+w))
    blk(1);imp(0,k);blk(-1);imp(k,2*k-2);return C,u
D={n:check(S[n])[0] for n in S};print(D);r=[]
for n in range(14,int(sys.argv[2])+1,2):
    q=n//2;odd=q%2==1;k=q+1 if odd else q;S[n],u=step(S[k],k,odd);D[n]=check(S[n])[0]
    assert D[n]<=2*D[k]+n*u and 4*D[n]<7*n*n;r.append((n,D[n],round(D[n]/n/n,3)))
print('all valid; (n,D,D/n^2):',r[:12],'...',r[-3:],'max ratio',max(x[2] for x in r))
