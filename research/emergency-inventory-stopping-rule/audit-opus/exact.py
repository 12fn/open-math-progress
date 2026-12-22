"""Exact (Fraction) verifier for false stops, written without reference to check.py. Standard library only.

For (s,S,t,T) the average-cost equations are solved exactly by one forward pass: every relative value is
a+b*g+c*z with z=f(T)+Ke+ce*T, closed by N(S)=0 and the definition of z. Then the inequality
  g <= rate-cost(x,y) + sum of rates*(V(dest)-V(x))
is checked for EVERY emergency target y>=i (constant continuation above level L), which proves
cost >= g for every policy with that (s,S), any (t,T). 'cap' mode checks instead S2<=S1.
Usage: exact.py   (runs the instances below; every printed inequality is exact)"""
from fractions import Fraction as Q
import sys
def solve(p,s,S,t,T,L):
    lam,mu,nu,h,b,Ko,Ke,co,ce=p; f=[None]*(L+1); N=[None]*(L+1); w=lam+mu
    for i in range(L+1):
        r=[lam*b,Q(-1),Q(0)] if i==0 else [h*i+lam*f[i-1][0],-1+lam*f[i-1][1],lam*f[i-1][2]]
        d=lam+nu if i else nu
        if i<=s:
            r[0]+=nu*(Ko+co*(S-i)); f[i]=[x/d for x in r]; continue
        q=[Q(h*i),Q(-1),Q(0)]
        if i==s+1: q[0]+=lam*(Ko+co*(S-s))
        else: q=[x+lam*y for x,y in zip(q,N[i-1])]
        if t is not None and i<=t:
            q[0]-=mu*ce*i; q[2]+=mu; N[i]=[x/w for x in q]; f[i]=[(x+nu*y)/d for x,y in zip(r,N[i])]
        else:
            e=d-mu*nu/w; f[i]=[(x+nu*y/w)/e for x,y in zip(r,q)]; N[i]=[(x+mu*y)/w for x,y in zip(q,f[i])]
    a1,b1,c1=N[S]
    if t is None: g=-a1/b1; z=Q(0)
    else:
        a2,b2,c2=f[T][0]+Ke+ce*T,f[T][1],f[T][2]-1; D=b1*c2-b2*c1
        g=-(a1*c2-a2*c1)/D; z=-(b1*a2-b2*a1)/D
    ev=lambda u:None if u is None else u[0]+u[1]*g+u[2]*z
    return g,[ev(u) for u in f],[ev(u) for u in N]
def improve(p,s,S,F,L):
    """float-free policy improvement step inside the threshold class"""
    Ke,ce=p[6],p[8]; T=min(range(s+1,L+1),key=lambda y:F[y]+ce*y); z=F[T]+Ke+ce*T
    ts=[i for i in range(s+1,T) if z-ce*i<F[i]]
    return (max(ts),T) if ts else (None,None)
def certify(p,s,S,L,cap):
    """returns (exact inf over (t,T), attaining (t,T)); raises if the Bellman check fails"""
    lam,mu,nu,h,b,Ko,Ke,co,ce=p; M=S if cap else L; t=T=None; seen=set()
    while True:
        g,F,N=solve(p,s,S,t,T,M); nt=improve(p,s,S,F,M)
        if nt==(t,T) or nt in seen: break
        seen.add((t,T)); t,T=nt
    for i in range(M+1):                                                       # exact Bellman check
        rec=N[S]+Ko+co*(S-i) if i<=s else N[i]
        assert h*i+(lam*(F[i-1]-F[i]) if i else lam*b)+nu*(rec-F[i])==g
        if i<=s: continue
        dem=N[S]+Ko+co*(S-s) if i==s+1 else N[i-1]
        base=h*i+lam*(dem-N[i])-mu*N[i]
        vals=[base+mu*(F[y]+(Ke+ce*(y-i) if y>i else 0)) for y in range(i,M+1)]
        assert min(vals)==g,(s,S,t,T,i,'Bellman')
    if not cap: assert S<L and h*(L+1)-max(nu*(F[L]-N[L]),mu*(N[L]-F[L]))>=g,'tail'
    return g,(t,T)
def cert_any(p,s,S,L,cap):
    # the check is valid at whichever level L it passes; try several
    for M in [L]+[S+k for k in (4,8,12,16,20,25,30,36,42,50,60,75,90)]:
        try: return certify(p,s,S,M,cap)
        except AssertionError: pass
    raise AssertionError(('no certificate',s,S))
def F_exact(p,S,L,cap=False):
    return min((r[0],s,r[1]) for s in range(S) for r in [cert_any(p,s,S,L,cap)])
def policy_cost(p,s,S,t,T,L):
    """forward (balance-equation) cost by power-free exact elimination, independent of solve()"""
    lam,mu,nu,h,b,Ko,Ke,co,ce=p; M=max(S,T or 0); X=[('F',i) for i in range(M+1)]+[('N',i) for i in range(s+1,M+1)]
    ix={x:k for k,x in enumerate(X)}; n=len(X); A=[[Q(0)]*n for _ in range(n)]; c=[Q(0)]*n
    def go(x,y,r,k=0):
        A[ix[y]][ix[x]]+=r; A[ix[x]][ix[x]]-=r; c[ix[x]]+=r*k
    for m,i in X:
        x=(m,i); c[ix[x]]+=h*i
        if m=='F':
            if i: go(x,('F',i-1),lam)
            else: c[ix[x]]+=lam*b
            go(x,('N',S) if i<=s else ('N',i),nu,Ko+co*(S-i) if i<=s else 0)
        else:
            go(x,('N',S) if i==s+1 else ('N',i-1),lam,Ko+co*(S-s) if i==s+1 else 0)
            e=t is not None and i<=t; go(x,('F',T) if e else ('F',i),mu,Ke+ce*(T-i) if e else 0)
    A[-1]=[Q(1)]*n; rhs=[Q(0)]*(n-1)+[Q(1)]
    for j in range(n):
        k=next(k for k in range(j,n) if A[k][j]); A[j],A[k]=A[k],A[j]; rhs[j],rhs[k]=rhs[k],rhs[j]
        iv=1/A[j][j]; A[j]=[x*iv if x else x for x in A[j]]; rhs[j]*=iv
        for k in range(n):
            if k!=j and A[k][j]:
                m_=A[k][j]; A[k]=[x-m_*y if y else x for x,y in zip(A[k],A[j])]; rhs[k]-=m_*rhs[j]
    assert all(x>=0 for x in rhs); return sum(x*y for x,y in zip(rhs,c))
def q(*a): return tuple(Q(str(x)) for x in a)
def false_stop(name,p,stop,win,L,cap=False,quiet=False):
    print(f'== {name}: '+' '.join(f'{k}={v}' for k,v in zip('lam mu nu h b Ko Ke co ce'.split(),p))+('  [S2<=S1 only]' if cap else ''))
    vals=[]
    for S in range(1,stop+2):
        g,s,(t,T)=F_exact(p,S,L,cap); vals.append(g)
        assert policy_cost(p,s,S,t,T,L)==g
        if not quiet or S>=stop: print(f'  F({S}) = {float(g):.9f} at {(s,S,t,T)}')
    assert all(x>y for x,y in zip(vals,vals[1:stop])) and vals[stop]>vals[stop-1]
    c=policy_cost(p,*win,L); assert c<vals[stop-1] and (not cap or win[3] is None or win[3]<=win[1])
    print(f'  first stop {stop}; policy {win} costs {float(c):.9f}, less by {float(vals[stop-1]-c):.9f}; stop is {100*float(vals[stop-1]/c-1):.4f}% dearer. EXACT PASS',flush=True)
    return vals,c
if __name__=='__main__':
    v,c=false_stop('claimed instance',q(1,'0.1','0.1',1,50,4,29,1,8),5,(0,11,7,13),23)
    assert v==[Q(386659808107165,20615497688071),Q(7849312155250465,432925451449491),Q(122544272203471615,6823729734751501),Q(1712659633380352765,95676524770337511),Q(22515179154640530415,1258596749354422621),Q(284747367331997334565,15906114011705748831)] and c==Q(4397184937947510680215,246969394238454237141)
    print('  all seven printed fractions reproduced exactly')
    for rat,r,st,win in [(3,'1',8,(14,28,None,None)),(3,'0.8',8,(0,26,13,27)),(3,'0.5',9,(0,23,12,25)),(5,'1',8,(14,28,None,None)),(5,'0.8',8,(14,27,None,None)),(5,'0.5',9,(12,26,None,None)),(5,'0.25',9,(0,20,10,24))]:
        false_stop(f'paper Table 7, Ke/Ko={rat}, 1/nu=1, mu/nu={r}',q(5,r,1,1,100,10,10*rat,5,5),st,win,60,quiet=True)
