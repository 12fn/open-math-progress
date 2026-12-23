import mpmath as mp; mp.mp.dps=30
def Y(c,e):
    e=mp.mpf(e); s=mp.mpf(c)*e; x=s/(1+s); q=1-x; b=1-e*e; t=0
    for k in range(int(12/e)+4):
        u=q*(b**k if k else 1); a=x+u; t+=x*q**k*((1+a)*a**k-(1+u)*u**k)
    return t
print(Y(1,1),Y('1.56','.01'))
# original double-sum/first principles for (x,beta): simulate E(1-beta)^{MM'} exactly by enumeration
def Yenum(x,be,N=60):
    from math import comb
    q=1-x; tot=0
    for l in range(N):
        for m in range(N):
            w=x*x*q**(l+m)
            if l<=m: tot+=w*sum(comb(m-l,j)*q**j*x**(m-l-j)*(1-be)**(m*(l+j)) for j in range(m-l+1))
            else: tot+=w*sum(comb(l-1-m,j)*q**j*x**(l-1-m-j)*(1-be)**(l*(m+j)) for j in range(l-m))
    return tot
x=mp.mpf('0.3');e=mp.mpf('0.4'); s=x/(1-x); print(Yenum(x,e*e),Y(s/e,e)); assert abs(Yenum(x,e*e)-Y(s/e,e))<1e-12
# pointwise conjecture Y>=Yt
J=lambda a:mp.sqrt(mp.pi)/2*mp.exp(a*a/4)*mp.erfc(a/2)
Yt=lambda c:2*c*(J(c)-J(2*c))
mp.mp.dps=50
worst=min(((Y(c,e)-Yt(c))/(e*Yt(c)*(1-Yt(c))),c,e) for c in [mp.mpf(10)**(mp.mpf(i)/6) for i in range(-9,10)] for e in [mp.mpf(1),mp.mpf('.9'),mp.mpf('.7'),mp.mpf('.5'),mp.mpf('.3'),mp.mpf('.1'),mp.mpf('.03'),mp.mpf('.01')])
print("pointwise worst normalised gap",mp.nstr(worst[0],6),mp.nstr(worst[1],5),mp.nstr(worst[2],4)); assert abs(worst[0]-0.453)<0.001
