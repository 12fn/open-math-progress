"""Ties the formulas used by both checkers to the paper's definition: P_e(v) = (1/N) min over decision rules of
sum_i sum_{y in Gamma_i} sum_{j!=i} p_j(y), i.e. N(1-P_e) = sum_y max_i p_i(y), by listing all 2^M readings and all N sites.
Exact arithmetic; also reproduces the source's own (M,N)=(7,8) example.  usage: check_model.py"""
import random
from fractions import Fraction as Q
from itertools import product
from check_all_M import correct, partitions, Phi
def direct(v,N,f,d):
    v=list(v)+[0]*(N-len(v)); site=[j for j,k in enumerate(v) for _ in range(k)]; tot=Q(0)
    for y in product((0,1),repeat=len(site)):
        best=Q(0)
        for i in range(N):
            p=Q(1)
            for s,o in zip(site,y): q=d if s==i else f; p*=q if o else 1-q
            best=max(best,p)
        tot+=best
    return tot
if __name__=="__main__":
    random.seed(5); n=0
    for M in range(1,7):
        for v in partitions(M,M):
            for N in (M,M+1,M+2):
                f,d=sorted(Q(random.randrange(0,30),29) for _ in range(2))
                if f==d: continue
                extra=N-(M+1)      # sites beyond the first empty one change nothing: only the maximum counts
                assert direct(v,N,f,d)==correct(v,f,d,len(v)<N),(v,N,f,d); n+=1
    # derivative at PD=PF is Phi/(f(1-f))
    for v in partitions(6,6):
        f=Q(1,3); e=Q(1,10**9); g=(correct(v,f,f+e,True)-1)/e; assert abs(g-Phi(v,f)/(f*(1-f)))<Q(1,10**6)
    # value at PD=1
    for v in partitions(6,6):
        f=Q(2,7); s=Q(1); p=Q(1)
        for k in v: p*=1-f**k; s+=p
        assert s==correct(v,f,Q(1),True)
    P=list(partitions(7,7))
    for f,d,w in (("46/100","6/10",(3,2,1,1)),("48/100","6/10",(2,2,2,1)),("48/100","5/10",(3,2,1,1))):
        r=sorted(((correct(v,Q(f),Q(d),True),v) for v in P),reverse=True); print("source example, M=7:",f,d,"optimum",r[0][1],"lead",float(r[0][0]-r[1][0])); assert r[0][1]==w and r[0][0]>r[1][0]
    print("model checks passed:",n,"comparisons with the definition")
