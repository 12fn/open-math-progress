# Numerical test (mpmath) of the construction in Theorem 5: n patches, n-1 windows, first in the limit problem and then for the real S diag(g_i(t)).
# usage: python3 check_hierarchy.py                  n = 3, 4, 5
#        python3 check_hierarchy.py --altered edge   the weight of the new edge doubled; must end with REJECTED and exit code 1
import sys
if not __debug__: sys.exit('refusing to run under -O')
if sys.argv[1:] not in ([],['--altered','edge']): print('usage: python3 check_hierarchy.py [--altered edge]',file=sys.stderr); sys.exit(64)
FACTOR=2 if sys.argv[1:] else 1
def need(ok,msg):
    if not ok: print('REJECTED:',msg); sys.exit(1)
import mpmath as mp
mp.mp.dps=60
def top(L,v,x,quad=0):
    n=len(v); A=-L.copy()
    for i in range(n): A[i,i]+=x*v[i]
    return max(mp.eigsy(A,eigvals_only=True))
h=lambda L,v,x: top(L,v,x)/x**2
def a_of(L,v):          # h(0+) = v' L^+ v / n for mean-zero v
    n=len(v); M=L+mp.ones(n)/n; u=mp.lu_solve(M,mp.matrix(v)); return mp.fsum(u[i]*v[i] for i in range(n))/n
def attach(L,v,delta):
    n=len(v); a=a_of(L,v); w=FACTOR*n**2/a*delta**2; M=mp.zeros(n+1)
    for i in range(n):
        for j in range(n): M[i,j]=L[i,j]
    M[n-1,n-1]+=w; M[n,n]+=w; M[n-1,n]-=w; M[n,n-1]-=w
    return M,[x-delta for x in v]+[n*delta]
L=mp.matrix([[1,-1],[-1,1]]); v=[mp.mpf(1),mp.mpf(-1)]          # a = 1/2
pts=[('y',mp.mpf('0.02'))]
for step,delta in enumerate([mp.mpf('1e-7'),mp.mpf('1e-14'),mp.mpf('1e-21')]):
    L,v=attach(L,v,delta); n=len(v); a=a_of(L,v); pts+=[('z',delta),('y',delta*mp.mpf('0.0005'))]
    ys=[h(L,v,x) for k,x in pts if k=='y']; zs=[h(L,v,x) for k,x in pts if k=='z']
    print('n',n,'a',mp.nstr(a,10),'peaks',[mp.nstr(y,8) for y in ys],'troughs',[mp.nstr(z,8) for z in zs])
    need(min(ys)>max(zs)+mp.mpf('0.01') and len(ys)==n-1 and abs(mp.fsum(v))<1e-40,'peaks and troughs of h are not separated for n = %d'%n)
    H=(min(ys)+max(zs))/2; s=1/mp.sqrt(2*H); V=[s*x for x in v]                                     # level -> 1/2
    # the real model: S=I-eps^2 L (+ tiny mixing), c=1+eps(V+rho), equal mortality 1
    eps=mp.mpf(10)**-(8*n); rho=mp.mpf(10)**-32; xs=sorted(((x,k) for k,x in pts)); mp.mp.dps=60+20*n
    S=mp.eye(n)-eps**2*L; u=eps**4*mp.mpf(10)**-50; S=(1-u)*S+u*mp.ones(n)/n
    c=[1+eps*(x+rho) for x in V]; assert mp.fsum(c)>n and min(S[i,j] for i in range(n) for j in range(n))>0
    pat=''
    for x,k in [(mp.mpf(10)**-40,'0')]+xs+[(3/eps,'end')]:
        t=eps*x; g=[mp.exp(-t)*(1+y*t) for y in c]; A=mp.matrix(n,n)
        for i in range(n):
            for j in range(n): A[i,j]=mp.sqrt(g[i])*S[i,j]*mp.sqrt(g[j])
        pat+='+' if mp.isfinite(A[0,0]) and max(mp.eigsy(A,eigvals_only=True))>1 else '-'
    print('   real model signs at increasing t:',pat); need(pat=='++'+'-+'*(n-2)+'-','wrong signs in the real model')
    mp.mp.dps=60+20*n
print('ALL OK')
