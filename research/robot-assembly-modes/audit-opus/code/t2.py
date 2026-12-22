from hc import *
import itertools
def formula(pat):
    n=len(pat);m=sum(pat[i]==pat[(i+1)%n] for i in range(n)); S=[j for j in range(n) if pat[j-1]==pat[(j+1)%n]!=pat[j]]
    I=sum(1 for k in range(len(S)+1) for J in itertools.combinations(S,k) if not any((j+1)%n in J for j in J))
    return 2**(n+1)-2**(m+1)*I-(2 if m==0 else 0)
def pats(n):
    def rec(p,k):
        if len(p)==n: yield tuple(p);return
        for c in range(k+1): yield from rec(p+[c],max(k,c+1))
    return list(rec([],0))
if __name__=='__main__':
    bad=0
    for n in (3,4,5):
        for pat in pats(n):
            rng=np.random.default_rng(hash(pat)%1000)
            pt=[tuple((lambda z:(z,z.conjugate()))(rng.normal()+1j*rng.normal())) for _ in range(n)]
            C=[pt[k] for k in pat];r=list(rng.uniform(.5,2,n)+0j);t=list(rng.uniform(.5,2,n)+0j)
            R=solve(n,cyc(n),C,r,t,seed=3); f=formula(pat); ok=R['distinct']==f==R['torus']; bad+=not ok
            nc=len({complex(c[0]) for c in C})
            sv=nsep(R['sols'],C,r) if R['distinct'] else 0
            print(pat,'count',R['distinct'],'formula',f,'OK' if ok else 'BAD','svals',sv,flush=True)
    print('bad',bad)
