# own DP: Pareto-minimal states (floored), for the paper's lower maps and for near-true maps (RK4 window + exact gap)
import math
r,g=.05,.29; al=(.9,.001); be=(.3,.001/3)
L=lambda i,D: al[i]*D+be[i]*D*D
cc=lambda h:(1-math.exp(-2*g*h))/2
def gapf(n,h,E=None):
    S=n[0]+n[1];E=math.exp(r*h);q=E/(1+(E-1)*S);c=cc(h)
    return (q*((1-c)*n[0]+c*n[1]),q*((1-c)*n[1]+c*n[0]))
def lowp(n,d):
    if not d: return gapf(n,1.)
    n=[math.exp(-g/50-L(i,3))*n[i] for i in(0,1)]
    E=math.exp(r*.98);q=E/(1+(E-1)*sum(n))
    return tuple(q*((1-cc(1.))*n[i]+cc(.98)*n[1-i]) for i in(0,1))
def true(l,steps=60):
    def f(n,D):
        if D==0: return gapf(n,1.)
        a=D/l;h=l/steps
        F=lambda s,x,y:((r*(1-x-y)-g-al[0]*a-2*be[0]*a*a*s)*x+g*y,(r*(1-x-y)-g-al[1]*a-2*be[1]*a*a*s)*y+g*x)
        x,y=n
        for q in range(steps):
            s=q*h
            k1=F(s,x,y);k2=F(s+h/2,x+h/2*k1[0],y+h/2*k1[1]);k3=F(s+h/2,x+h/2*k2[0],y+h/2*k2[1]);k4=F(s+h,x+h*k3[0],y+h*k3[1])
            x+=h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);y+=h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
        return gapf((x,y),1-l)
    return f
def pareto(pts,eps):
    pts=sorted(pts);out=[];b=9
    for p in pts:
        if p[1]<b*(1-eps): out.append(p);b=p[1]
    return out
def dp(f,N,m,eps):
    T={0:[(.5,.5)]}
    for d in range(N):
        U={}
        for k,S in T.items():
            for dd in (0,1):
                if k+dd<=m: U.setdefault(k+dd,[]).extend(f(n,3*dd) for n in S)
        T={k:pareto(v,eps) for k,v in U.items()}
    return min((a+b,k) for k,v in T.items() for a,b in v), sum(map(len,T.values()))
for N,m in((2,1),(30,20)):
    print(N,'paper lower maps',dp(lowp,N,m,1e-4))
    for l in(.02,1e-3,1e-6):
        f=true(l); n=(.5,.5)
        for _ in range(N): n=f(n,3*m/N)
        print(N,'window',l,'best on/off (Pareto, slack<=N*1e-4)',dp(f,N,m,1e-4),'equal',sum(n))
