# definitions of Prop 2.4/2.5 versus the rewritten forms, 60 digits, several points
from mpmath import *
mp.dps=60
def p(k,m): return mpf(0) if k<0 else exp(-m+k*log(m)-loggamma(k+1))
w=0
for L1,L2 in ((1,4),(3,4),(mpf('1.5'),mpf('1.8'))):
    lam=mpf(L2)-L1;a=lam/log(mpf(L2)/L1);x=L1/a;y=L2/a;rho=x*exp(1-x)
    gp=lambda n,t:y**n*exp(-(y-1)*a*t); gm=lambda n,t:x**n*exp((1-x)*a*t)
    for n,l,t in ((5,3,mpf('0.7')),(12,4,mpf(3)),(0,3,mpf('0.4')),(7,2,mpf(4))):
        at=a*t; K=1500 if L1==mpf('1.5') else 700
        if 0<at<n+l:
            A=gp(n,t)*sum(rho**k*(p(n+k-1,at+k-l)-p(n+k,at+k-l)) for k in range(l+1,l+K))
            B=exp(-(y-1)*l)*sum((n+l-at)/(at+i)*p(n+l+i,y*(at+i)) for i in range(1,K)); w=max(w,abs(A/B-1))
        if at+l>n:
            A=gm(n,t)*sum(rho**k*(p(n+k-1,at+k+l)-p(n+k,at+k+l)) for k in range(K))
            B=-exp(-(1-x)*l)*sum((at+l-n)/(at+l+k)*p(n+k,x*(at+l+k)) for k in range(K)); w=max(w,abs(A/B-1))
        w=max(w,abs(gm(n,t)*p(n+l,at)/(x**-l*p(n+l,x*at))-1))
        if n: w=max(w,abs(gp(n,t)*p(n-1,at+l)/(y*exp((y-1)*l)*p(n-1,L2*t+y*l))-1))
print('largest relative deviation',nstr(w,3))
