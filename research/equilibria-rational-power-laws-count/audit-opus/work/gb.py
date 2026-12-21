# Independent length count: Groebner basis mod p in ORIGINAL variables z,w,r_i plus inverses t_i (r_i t_i = 1).
import sys, time
from fractions import Fraction
from sympy import symbols, groebner, Poly
from sympy.polys.orderings import grevlex
P=32003
def length_of(G, gens):
    # count standard monomials of zero-dim ideal from leading monomials
    lms=[Poly(g,*gens,modulus=P).monoms(order='grevlex')[0] for g in G.exprs]
    nv=len(gens)
    # check zero-dim: each variable has pure power
    pure={}
    for m in lms:
        nz=[i for i in range(nv) if m[i]>0]
        if len(nz)==1: pure[nz[0]]=min(pure.get(nz[0],10**9),m[nz[0]])
    if len(pure)<nv: return None
    # enumerate box
    cnt=0
    import itertools
    def divides(a,b): return all(x<=y for x,y in zip(a,b))
    def rec(i,cur):
        nonlocal cnt
        if i==nv:
            if not any(divides(m,cur) for m in lms): cnt+=1
            return
        for k in range(pure[i]):
            c=cur+[k]
            # prune
            if any(divides(m+(),tuple(c)+(0,)*(nv-i-1)) for m in lms): break
            rec(i+1,c)
    rec(0,[])
    return cnt
def count(exps, a, b, m):
    n=len(exps)
    z,w=symbols('z w'); r=symbols('r1:%d'%(n+1)); t=symbols('t1:%d'%(n+1))
    eqs=[]
    for i,e in enumerate(exps):
        p,q=e.numerator,e.denominator
        eqs.append(r[i]**q-(z-a[i])*(w-b[i]))
        eqs.append(r[i]*t[i]-1)
    eqs.append(z-sum(m[i]*t[i]**exps[i].numerator*(z-a[i]) for i in range(n)))
    eqs.append(w-sum(m[i]*t[i]**exps[i].numerator*(w-b[i]) for i in range(n)))
    gens=(z,w)+r+t
    G=groebner(eqs,*gens,modulus=P,order='grevlex',method='f5b')
    return length_of(G,gens)
def formula(exps):
    Q=1
    for e in exps: Q*=e.denominator
    E=sum(exps); s2=sum((e-1)**2 for e in exps)
    return Q*(1+E*E-s2)
if __name__=='__main__':
    F=Fraction
    cases=eval(sys.argv[1])
    for (exps,a,b,m,label) in cases:
        exps=[F(x) for x in exps]
        t0=time.time(); L=count(exps,a,b,m)
        print(label, [str(x) for x in exps], 'a=',a,'b=',b,'m=',m,'GB length=',L,'formula=',formula(exps),'OK' if L==formula(exps) else 'MISMATCH', '%.1fs'%(time.time()-t0), flush=True)
