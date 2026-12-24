"""Program 1 for the 101-centre example.  One light centre (workload 50) and K=100 heavy centres (workload 157),
N=580 jobs, C=401 servers.  Exact integers.  Follows greedy step by step, all kinds of upgrade compared at each step
(centres that are identical and have equal servers are the same kind), and asserts:
  greedy ends with 2 servers at the light centre, 4 at 99 heavies, 3 at one; (1; 4,...,4) is more than 4% better.
Weights are multiplied by 12^n so that all are integers (servers <= 5 are handled by the factor 60^n)."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
K,N,LI,HE=100,580,50,157; S=60
def times(a,load,c):
    """a(z) * sum_n f_c(n) (S z)^n, by the numerator polynomial and then the pole: O(N) steps"""
    x=load*S; num=[]; t=1; fac=1
    for j in range(c):                       # (1-j/c) x^j/j!
        if j: t*=x; fac*=j
        q,r=divmod((c-j)*t,c*fac); assert r==0; num.append(q)
    b=[0]*(N+1); step,r=divmod(x,c); assert r==0
    for n in range(N+1):
        b[n]=sum(num[j]*a[n-j] for j in range(min(c,n+1)))+(b[n-1]*step if n else 0)
    return b
ONE=[1]+[0]*N; P={}
def power(c,e):
    l=P.setdefault(c,[ONE])
    while len(l)<=e: l.append(times(l[-1],HE,c))
    return l[e]
def dot(a,b,n): return sum(a[i]*b[n-i] for i in range(n+1))
def th(light,groups):                        # groups: list of (servers, how many heavies), at most 3
    groups=[g for g in groups if g[1]]; groups.sort(key=lambda g:g[1])
    a=times(ONE,LI,light)
    for c,e in groups[:-1]:
        if e<=2:
            for _ in range(e): a=times(a,HE,c)
        else: big=power(c,e); last=(c,e)
    c,e=groups[-1]
    small=[g for g in groups[:-1] if g[1]>2]; assert len(small)<=1
    if small:
        w=power(*small[0]); lt=times(w,LI,light)
        for cc,ee in groups[:-1]:
            if ee<=2:
                for _ in range(ee): lt=times(lt,HE,cc)
        a=lt
    b=power(c,e); return S*dot(a,b,N-1),dot(a,b,N)
def lt(p,q): return p[0]*q[1]<q[0]*p[1]
if __name__=='__main__':
    light,c,u=1,1,0; when=None; kinds=0                # K-u heavies with c servers, u with c+1
    for step in range(401-(K+1)):
        opt={'light':th(light+1,[(c,K-u),(c+1,u)]),'low':th(light,[(c,K-u-1),(c+1,u+1)])}
        if u: opt['high']=th(light,[(c,K-u),(c+1,u-1),(c+2,1)])
        best=max(opt,key=lambda k:F(*opt[k])); assert all(k==best or lt(opt[k],opt[best]) for k in opt)
        kinds+=len(opt); assert best!='high'
        if best=='light': light+=1; when=(c,u)
        else:
            u+=1
            if u==K: c+=1;u=0
    assert (light,c,u)==(2,3,99),(light,c,u)
    g=F(*th(2,[(3,1),(4,99)])); o=F(*th(1,[(4,100)])); loss=1-g/o
    assert when==(3,0) and kinds==896,(when,kinds)
    assert F(409363845658,10**13)<loss<F(409363845660,10**13)
    assert f"{float(g*50):.9f}"=="0.955377140" and f"{float(o*50):.9f}"=="0.996156172"
    print("light centre upgraded when heavies were",when,"loss",float(loss),"TH*50 greedy",float(g*50),"better",float(o*50))
    print("CHECK PASSED")
