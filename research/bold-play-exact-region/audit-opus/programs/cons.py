from mpmath import mp, mpf, power
import random; mp.dps=80; random.seed(7)
def B(b,r,w,x):
    a=mpf(0);m=mpf(1)
    while m>mpf(10)**-70:
        if x>=1: return a+m
        if x<=0: return a
        y=x/b
        if y>=1: a+=m*w; m*=1-w; x=(y-1)/r
        else: m*=w; x=y
    return a
bad=0;n=0;mx=mpf(-1);U=[0]*9
for T in range(400):
    r=mpf(random.uniform(.6185,.995)); s=r+r*r-1; a=s*mpf(random.random())**random.choice([1,3]); b=(1+a)/(1+r); p=1/(1+r); d=(1-r)/r**2
    if T%2:  # just past the switch by bisection
        lo,hi=mpf(.5),p
        for _ in range(110):
            w=(lo+hi)/2
            if (1-w)**2*B(b,r,w,d)>=w*(2*w-1): lo=w
            else: hi=w
        w=hi+(p-hi)*mpf(10)**-random.randint(1,12)
    else: w=p-(p-mpf(.5))*mpf(random.random())**2
    D=w*(2*w-1)-(1-w)**2*B(b,r,w,d); t=(1-b)/(r*b)
    if D<=mpf(10)**-40: continue
    m=0
    while b**m>=t: m+=1
    if w**(2*m)*D<mpf(10)**-45: continue
    zp=b**m*b/r; u=b**(m+1); v=b**m*r*b*zp
    x=b+r*b*u; y=b*v; f=b*(x+r*y); st=b*(x-y)
    X=(f+r*st)/(1+a);Y=(f-st)/(1+a)
    # parents/children lie exactly at jump points: nudge right by eps (B right continuous)
    e=mpf(10)**-72
    exc=w*B(b,r,w,X+e)+(1-w)*B(b,r,w,Y+e)-B(b,r,w,f+2*e)
    n+=1
    if not(0<st<f<1) or abs(exc/(w**(2*m+1)*(1-w)*D)-1)>mpf(10)**-15: bad+=1; print(r,a,w,exc,D)
print("constructed bets",n,"mismatch",bad)
