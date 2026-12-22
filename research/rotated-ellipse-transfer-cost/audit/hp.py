# 50-digit local optimisation over (th1,th2,h) (asymmetric start), path and other corner approaches.
from mpmath import mp, mpf, sqrt, cos, sin, atan2, findroot, hypot, pi, atan
import mpmath as m
mp.dps=50
def C(t1,t2,h,a,b):
    q1=1+b*cos(t1)-a*sin(t1); q2=1+b*cos(t2)+a*sin(t2); A=h*h*q1-1; B=h*h*q2-1; D=sin(t2-t1)
    ex=(A*sin(t2)-B*sin(t1))/D; ey=(B*cos(t1)-A*cos(t2))/D
    if ex*ex+ey*ey>=1: return mpf(10)
    f=lambda t,s:hypot((ex*sin(t)-ey*cos(t))/h-(b*sin(t)+s*a*cos(t)),(1+ex*cos(t)+ey*sin(t))/h-(1+b*cos(t)-s*a*sin(t)))
    return f(t1,1)+f(t2,-1)
def nm(f,P,step,it=700):
    n=len(P); S=[P]+[[P[j]+(step[j] if i==j else 0) for j in range(n)] for i in range(n)]
    S=[(f(p),p) for p in S]
    for _ in range(it):
        S.sort(key=lambda z:z[0]); 
        if S[-1][0]-S[0][0]<S[0][0]*mpf(10)**-16: break
        c=[sum(s[1][j] for s in S[:-1])/n for j in range(n)]
        g=lambda k:(lambda p:(f(p),p))([c[j]+k*(c[j]-S[-1][1][j]) for j in range(n)])
        r=g(1)
        if r[0]<S[0][0]: e=g(2); S[-1]=min(r,e,key=lambda z:z[0])
        elif r[0]<S[-2][0]: S[-1]=r
        else:
            k=g(mpf(1)/2 if r[0]<S[-1][0] else -mpf(1)/2)
            if k[0]<min(S[-1][0],r[0]): S[-1]=k
            else: S=[S[0]]+[(lambda p:(f(p),p))([(p0+q0)/2 for p0,q0 in zip(S[0][1],s[1])]) for s in S[1:]]
    return min(S,key=lambda z:z[0])
def run(a,b,u,L):
    f=lambda z:C(pi+u*z[0],pi-u*z[1],1+(1/L-1)*z[2],a,b)
    best=None
    for s in([1,1,1],[mpf('1.6'),mpf('.7'),mpf('.8')],[mpf('.5'),mpf('1.2'),mpf('1.5')]):
        r=nm(f,[mpf(v) for v in s],[mpf('.2')]*3); r=nm(f,r[1],[mpf('.05')]*3)
        if best is None or r[0]<best[0]: best=r
    return best
def simple(a,b): 
    z=1-a if b*b<1-a else 1+a
    return 2*abs(z-sqrt(z)), b*b<1-a
print("claim 1: x, C/(2x^4), (6)bound/(2x^4), 2xR, R*2sqrt(2(1-e)), asym of contacts")
for xs in('.2','.1','.03','.01','.001','1e-4'):
    x=mpf(xs); a=x**3; b=sqrt(1-x*x); e=hypot(a,b); c,z=run(a,b,m.asin(x),1+x*x); B=simple(a,b)[0]; T=2*x**4/b; ep=T/2/(1-e)
    lb=2*a/(1+1/((1-ep)*(x-a)))
    print(xs,*[m.nstr(v,10) for v in(c/(2*x**4),lb/(2*x**4),2*x*B/c,B/c*2*sqrt(2*(1-e)),z[0]-z[1])],flush=True)
print("claim 2: a=x^k and a >> x approaches: x,k -> R, 2xR, minus admissible, C/a, section-4 general cost/a")
for k in('2.5','2','1.5','1.1','1.01','a=.9x'):
    for xs in('.1','.01','.001','.0001'):
        x=mpf(xs); a=mpf('.9')*x if k=='a=.9x' else x**mpf(k); b=sqrt(1-x*x); B,ok=simple(a,b)
        u=max(x,(2*a)**(mpf(1)/3)); w=sqrt(1-u*u); d=a/u  # author sign convention: t=(-su,-w), L=1-a/u
        L=1-d; q=1-a*u-b*w; S=(L*L-q)/(L*w); gen=2*abs(d*q/(L*w)) if 0<S<L and L>0 else None
        # start from both families
        c1=run(a,b,m.asin(u),L); r=c1
        try:
            c2=run(a,b,m.asin(x),1+a/x); r=min(c1,c2,key=lambda z:z[0])
        except Exception: pass
        print(k,xs,m.nstr(B/r[0],8),m.nstr(2*x*B/r[0],6),ok,m.nstr(r[0]/a,6),m.nstr(gen/a,6) if gen else None,flush=True)
