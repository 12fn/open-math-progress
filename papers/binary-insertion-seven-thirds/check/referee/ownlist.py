# Upper bounds from exclusions that this program finds itself. Needs numpy.
# exclusions generated here from the definition: minimal words with exponent > 7/3 up to length N
from upper_ref import *
def viol(w):
    n=len(w)
    return any(all(w[n-1-i]==w[n-1-i-p] for i in range(7*p//3+1-p)) for p in range(1,n) if 7*p//3+1<=n)
def own(N):
    lev=['0','1'];S=set(lev);M=[]
    for n in range(2,N+1):
        nx=[]
        for w in lev:
            for c in '01':
                x=w+c
                if x[1:] not in S and n>2: continue
                (M if viol(x) else nx).append(x)
        lev=nx;S=set(nx)
    return M
import sys
for N in (20,30,37):
    M=own(N); print('N',N,'minimal forbidden words',len(M),flush=True)
    for m,lst in (('I',[F(4,37),F(3,26),F(1,7),F(1,6)]),('S',[F(12,43),F(8,27),F(1,3),F(4,11)])):
        g=Graph(m,M,[]); g.build(); ok=[]
        for q in lst:
            # feasibility with iteration cap 1500
            E=g.E;u,v=E[:,0],E[:,1];s=q.denominator*E[:,2]-q.numerator*E[:,3];h=np.zeros(g.n,dtype=np.int64)
            for it in range(1500):
                k=h.copy();np.maximum.at(k,v,h[u]+s)
                if (k==h).all(): ok.append((str(q),int(h.max())));break
                h=k
        print('  ',m,'states',g.n,'feasible means (max potential):',ok,flush=True)
    theirs={l.strip() for i in 'IS' for l in open(D+f'words_{i}.txt')}
    a=[w for w in theirs if len(w)<=N]; print('   listed words of length <=N that are not minimal:',len([w for w in a if w not in set(M)]),'of',len(a),'max listed length',max(map(len,theirs)))
