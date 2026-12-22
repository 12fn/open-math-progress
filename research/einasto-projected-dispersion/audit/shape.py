# Sign pattern of S'(t), t=R^2, over X=t^{1/(2n)}=R^{1/n} in [1e-24 (or lower), 1e3], 45 digits.
# S'(t) = -(1/2)[ int y^-1/2 q /D - P int y^-1/2 w / D^2 ], trapezoid rule in log y.
import sys,time
from mpmath import mp, mpf, gammainc, gamma, exp, log, sqrt, pi, hyp1f1
mp.dps=45
def funcs(n):
    a=1/(2*n); G3=gamma(3*n)
    def g(X):   # int_0^1 u^2 exp(-u^{1/n} X) du
        if X<30: return exp(-X)*hyp1f1(1,3*n+1,X)/3
        return n*(G3-gammainc(3*n,X))/X**(3*n)
    return a,g
def moments(n,t,h=mpf('0.15'),second=None):
    a,g=funcs(n); X0=t**a
    if a>1: h=h/a
    lo=log(min(t,t/X0))-150; hi=log((X0+110)**(1/a))
    N=int((hi-lo)/h)+1
    P=D=P1=D1=mpf(0); pts=[]
    for i in range(N+1):
        y=exp(lo+i*h); x=t+y; X=x**a
        w=a*X/x*exp(X0-X); q=exp(X0-X)*g(X)/2
        s=sqrt(y); P+=y*s*q; D+=y*s*w; P1+=s*q; D1+=s*w
        if second: pts.append((y,q,w))
    S=P/D; dS=-(P1-S*D1)/(2*D)      # common factor h cancels
    if second:
        q0=g(X0)/2; w0=a*X0/t; k0=q0-S*w0
        H2=-sum((q-S*w-k0)/sqrt(y) for y,q,w in pts)/4
        # tail y>e^hi: k~0 -> -k0*2/sqrt(Y); in units of sum multiply by h
        Y=exp(hi); H2=H2*h-mpf(1)/4*(-k0*2/sqrt(Y))
        return S,dS,H2/(D*h)
    return S,dS
if __name__=='__main__':
    ns=sys.argv[1].split(',')
    for s in ns:
        n=mpf(s); T0=time.time()
        a=1/(2*n); tmin=mpf(10)**(-34) if 0.62<n<0.64 else mpf(10)**(-16)
        x0=log(tmin**a); x1=log(mpf(1000)); M=64
        grid=[exp((x0+(x1-x0)*i/M)/a) for i in range(M+1)]
        sg=[];Ss=[]
        for t in grid:
            S,d=moments(n,t); Ss.append(S); sg.append(1 if d>0 else -1)
        ch=[i for i in range(M) if sg[i]!=sg[i+1]]
        out=f"n={s:22s} signs {''.join('+' if v>0 else '-' for v in sg)}"
        for i in ch:
            l,r=grid[i],grid[i+1]
            for _ in range(28):
                m=sqrt(l*r)
                if (moments(n,m)[1]>0)==(sg[i]>0): l=m
                else: r=m
            S,d,dd=moments(n,sqrt(l*r),second=True)
            out+=f"\n   stationary R={mp.nstr(sqrt(l),8)} (sign {sg[i]:+d}->{sg[i+1]:+d}) sigma_max/sigma_first={mp.nstr(sqrt(S/Ss[0]),12)} t^2 S''/S={mp.nstr(dd*l*l/S,6)}"
        print(out,f"\n   last S {mp.nstr(Ss[-1],5)} [{time.time()-T0:.0f}s]",flush=True)
