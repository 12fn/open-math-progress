"""Reduced objectives for the seven irrational squared optima."""
from fractions import Fraction as Q
from univar import P, X, poly

def relation(f,A,B):
    """Find a dependence of homogeneous powers modulo f, low powers first."""
    d=len(f)-1
    rows={}
    for i in range(d+1):
        v=(A**i*B**(d-i))%f
        u=X**i
        while v:
            if len(v) not in rows:
                rows[len(v)]=(v,u)
                break
            w,p=rows[len(v)]
            t=v[-1]/w[-1]
            v,u=v-w*t,u-p*t
        else:
            return u.primitive()
    raise ValueError

def other():
    r=X
    return {
     1:(14*r**2-12*r+1,r*(5-20*r+14*r**2)**2,P(1)),
     59520:(6*r**2-1,r*(6*r**2-5)**2,P(1)),
     281:(poly(-3,2,3),(1+r**2)+(3-r**2)*(2*r**2+(3-r**2)*r)*Q(1,2),1+r**2),
     1102:(poly(1,-7,-3,1),(r**2-2*r-1)**2*Q(1,4)+4*(1-r**2),P(1))}

def pairs():
    y=X
    return {
       14:(poly(-24,121,-186,90),9*(1-y)*y**2,(1-y)**3+y*(4*y-3)**2),
       2177:(poly(9,-21,-14,22,20),(1-y)**3,9*(1-y)*y**2+y*(3-2*y)**2),
       4110:(poly(-1,10,-28,20),(1-y)*(1+2*y)**2,y*(4*y-3)**2)}

def sign_list(f,a=0,b=1):
    d=len(f)-1
    return sum(c*(a+b*X)**i*(1+X)**(d-i) for i,c in enumerate(f)).primitive()

if __name__=='__main__':
    L=other()
    for n,(f,U,V) in pairs().items():
        L[n]=f,(U.der()-V.der())**2*U,U.der()**2
        print(n, (U.der()**2*V-V.der()**2*U)//f)
    for n,(f,A,B) in L.items():
        print(n,relation(f,A,B),sign_list(f,-1 if n==1102 else 0))
        import decimal
        decimal.getcontext().prec=42
        for j in range(100):
            l,r=Q(j,100),Q(j+1,100)
            if f.at(l)*f.at(r)>=0: continue
            for _ in range(120):
                m=(l+r)/2
                if f.at(l)*f.at(m)<0:r=m
                else:l=m
            t=A.at(l)/B.at(l)
            dt=lambda t:decimal.Decimal(t.numerator)/t.denominator
            if n in pairs():
                _,U,V=pairs()[n]
                # The rational quotient A/B may give the difference at
                # extraneous roots of the squared stationarity equation.
                print(dt(l),dt(U.at(l)).sqrt()+dt(V.at(l)).sqrt())
            else:
                print(dt(l),dt(t).sqrt())
