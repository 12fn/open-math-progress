# Referee program: key inequality by weighted AM-GM (SymPy), interval checks, end point constants. s = alpha.
from mpmath import iv, mp, mpf
import sympy as sp
iv.dps=30; mp.dps=40
# 1. AM-GM identity: y + y^(1-s) = (1-1/s)*(s y/(s-1)) + (1/s)*(s y^(1-s)) >= s (s-1)^(-(s-1)/s), y cancels
s,y=sp.symbols('s y',positive=True); t=sp.symbols('t',positive=True) # s=1+t
gm=((1-1/(1+t))*(sp.log((1+t)*y/t))+(1/(1+t))*sp.log((1+t)*y**(-t)))
print('log GM - log bound =',sp.simplify(sp.expand_log(gm-(sp.log(1+t)-t/(1+t)*sp.log(t)),force=True)))
lamlog=2*sp.log(1+t)-(2+t)*(sp.log(1+t)-t/(1+t)*sp.log(t))
Mlog=(t/(1+t))*((2+t)*sp.log(t)-(1+t)*sp.log(1+t))
print('log bound of derivative - (s-1)/s log M =',sp.simplify(sp.expand(lamlog-Mlog)))
# 2. direct boxes for D<1 on s in [1,4.14], y in [1,4], no closed form used; y>=4: D<=s^2 4^-(s+1)<1
def D(S,Y): return S**2*iv.exp(-(S+1)*iv.log(Y+iv.exp((1-S)*iv.log(Y))))
def Dlog_ok(sl,sh,yl,yh):
    S=iv.mpf([sl,sh]);Y=iv.mpf([yl,yh])
    # mean-value form in y for log D: h=2 log s-(s+1) log g; h_y=-(s+1) g'/g
    ym=iv.mpf((yl+yh)/2); g0=ym+iv.exp((1-S)*iv.log(ym)); h0=2*iv.log(S)-(S+1)*iv.log(g0)
    g=Y+iv.exp((1-S)*iv.log(Y)); gp=1-(S-1)*iv.exp(-S*iv.log(Y))
    h=h0-(S+1)*gp/g*(Y-ym)
    return h.b<0
n=0
# s-range: 1..4.14
st=[(1+mpf(314)*i/10000, 1+mpf(314)*(i+1)/10000,1+mpf(3)*j/10,1+mpf(3)*(j+1)/10) for i in range(100) for j in range(10)]
while st:
    a,b,c,d=st.pop(); n+=1
    if Dlog_ok(a,b,c,d): continue
    if n>400000: print('STUCK',a,b,c,d);break
    if (b-a)*3>(d-c): m=(a+b)/2; st+=[(a,m,c,d),(m,b,c,d)]
    else: m=(c+d)/2; st+=[(a,b,c,m),(a,b,m,d)]
print('boxes',n,'all D<1 on [1,4.14]x[1,4]' if not st else 'FAILED')
# 3. s0 enclosure and end point constants
F=lambda S:(S+1)*iv.log(S-1)-S*iv.log(S)
lo,hi=mpf(4),mpf(5)
for _ in range(80):
    m=(lo+hi)/2
    v=F(iv.mpf(m))
    if v.b<0: lo=m
    elif v.a>0: hi=m
    else: break
print('s0 in',mp.nstr(lo,22),mp.nstr(hi,22)); S=iv.mpf(['4.141','4.142'])
y0=iv.exp(iv.log(S-1)/S); print('coarse s in [4.141,4.142]: y0',y0,' g(y0)=s^(2/(s+1))',iv.exp(2*iv.log(S)/(S+1)),' g2(2)',S*(S-1)*iv.exp(-(S+1)*iv.log(iv.mpf(2))))
print('.18/1.75>.1',.18/1.75>.1,' .69^2/2<.2381',.69**2/2<.2381,' .5/1.2381>.4',.5/1.2381>.4,' .4*.67^2>1/6',.4*.67**2>1/6)
S=iv.mpf([lo,hi]); w=mpf(1)
from mpmath import findroot
N=4000; s0=(lo+hi)/2; Y0=(s0-1)**(1/s0); d=lambda Y:s0**2*(Y+Y**(1-s0))**(-(s0+1))
print('min (1-D)/(y-y0)^2 on [1,2] (sampled):',mp.nstr(min((1-d(1+mpf(i)/N))/(1+mpf(i)/N-Y0)**2 for i in range(N+1)),8),' 1-D(2)=',mp.nstr(1-d(mpf(2)),8))
c=(s0**2-1)/(6*Y0**2); print('exact asymptotic const 2/sqrt(c), c=(s0^2-1)/(6 y0^2):',mp.nstr(2/mp.sqrt(c),10), 'y0-s0/(s0-1)=',mp.nstr(Y0-s0/(s0-1),3))
