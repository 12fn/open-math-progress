# Referee: evolve the shell in proper time with the SECOND junction equation (never using V or conservation),
# sigma from the first; measure oscillation period / check sign and size of V. Also rebuild V from the ODE sigma(r).
import mpmath as mp
mp.mp.dps=40; pi=mp.pi
def setup(eps,x,b,law):
    a=mp.mpf(x); m=(mp.mpf(1),1+mp.mpf(eps)); z=[mp.sqrt(1-2*q/a) for q in m]
    s0=-sum(z)/(4*pi*a); p0=sum(q/a**2/y for q,y in zip(m,z))/(8*pi)-s0/2
    if law=='local': p=lambda s,r:p0+b*(s-s0)+(1/r-1/a)/pi
    if law=='const': p=lambda s,r:p0+b*(s-s0)-(r-a)/(pi*a*a)
    return a,m,s0,p0,p
def rhs(y,m,p):
    r,rd=y; A=[mp.sqrt(1-2*q/r+rd*rd) for q in m]; s=-sum(A)/(4*pi*r)
    return (rd,(8*pi*p(s,r)+4*pi*s-sum(q/r**2/c for q,c in zip(m,A)))/sum(1/c for c in A))
def step(y,h,m,p):
    k1=rhs(y,m,p);k2=rhs([y[i]+h/2*k1[i] for i in(0,1)],m,p);k3=rhs([y[i]+h/2*k2[i] for i in(0,1)],m,p);k4=rhs([y[i]+h*k3[i] for i in(0,1)],m,p)
    return [y[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in(0,1)]
def pred(a,m,b):
    u,v=[mp.sqrt(1-2*q/a) for q in m]; return ((8-(u**-3+v**-3+3*u+3*v)/4)+b*(1/u+1/v-3*u-3*v))/((1/u+1/v)*a*a)
print("linear test: acceleration rdd(a+d,0)/d vs -V'' predicted, and oscillation half period")
for eps,x,b in[(0,3,2),(0,4,'.5'),(0,'2.2',30),(1,8,'.3'),('-0.5','2.6',1),(-1,'2.2',9),(-1,'2.5',2),(-1,'2.5',9),(-1,'2.25',3)]:
    b=mp.mpf(b);a,m,s0,p0,p=setup(eps,x,b,'local'); V2=pred(a,m,b)
    d=mp.mpf(10)**-14*a; acc=(rhs((a+d,mp.mpf(0)),m,p)[1]-rhs((a-d,mp.mpf(0)),m,p)[1])/(2*d)
    msg=''
    if V2>0:
        T=2*pi/mp.sqrt(V2); n=400; h=T/2/n; e=mp.mpf(10)**-10; y=[a,e]
        for i in range(n): y=step(y,h,m,p)
        msg=' after half predicted period: (r-a)/(e/w)=%s, rd/e=%s'%(mp.nstr((y[0]-a)*mp.sqrt(V2)/e,5),mp.nstr(y[1]/e,8))
    print(eps,x,mp.nstr(b,4),"V''=",mp.nstr(V2,10),' -rdd/d=',mp.nstr(-acc,10),msg)
print('V at the exception from sigma ODE (taylor ode), unsquared root solve; V/x^3 and V/x^4')
for law in('local','const'):
  for b in(3,5,6,8):
    a,m,s0,p0,p=setup(-1,mp.mpf(9)/4,mp.mpf(b),law)
    row=[]
    for x in('1e-3','-1e-3','1e-4','-1e-4'):
        x=mp.mpf(x); n=60; h=a*x/n; r=a; s=s0; f=lambda r,s:-2*(s+p(s,r))/r
        for i in range(n):
            k1=f(r,s);k2=f(r+h/2,s+h/2*k1);k3=f(r+h/2,s+h/2*k2);k4=f(r+h,s+h*k3); s+=h/6*(k1+2*k2+2*k3+k4); r+=h
        g=lambda V:sum(mp.sqrt(1-2*q/r-2*V) for q in m)+4*pi*r*s
        lo,hi=mp.mpf('-.01'),mp.mpf('.01')
        for i in range(130):
            mid=(lo+hi)/2
            if g(mid)>0: lo=mid
            else: hi=mid
        row.append((lo/x**3,lo/x**4))
    ext=[mp.nstr((row[i][0]+row[i+1][0])/2,8) for i in(0,2)]
    print(law,'b',b,'cubic(sym. part)',ext,' V/x^4 at +-1e-4',mp.nstr(row[2][1],8),mp.nstr(row[3][1],8))
