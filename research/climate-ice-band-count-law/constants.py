"""Enclose the asymptotic constants by integer interval arithmetic."""
from certify import (I,S,box,interval,inside,require,c,ice,land,sea,B,D,
                     Q,sun,robin,slope,gr,rstar)

def root(x):
    require(x.lo>0,'positive')
    def lower(y):
        n=y*S*S
        t=1<<((n.bit_length()+2)//3)
        while True:
            a=(2*t+n//(t*t))//3
            if a>=t:
                require(t**3<=n<(t+1)**3,'cube')
                return t
            t=a
    return I(lower(x.lo),lower(x.hi)+1)

def data(x):
    a=D*(1-x*x)
    plus=Q*land*sun(x)-203+B
    minus=203-B-Q*ice*sun(x)
    T=1/plus+1/minus
    d=root(a/T)
    return a,plus,minus,d,d*d/a

def second(x):
    # (d^2/a)'' via logarithmic derivatives of a, plus, minus. plus+minus = .3 Q s
    a,b,g,d,f=data(x)
    L=M=box(0)
    for y,j,w in ((a,-2*D,-1),(b,-box('1.432')*land*Q,2),
                  (g,box('1.432')*ice*Q,2),(b+g,-box('1.432')*(land-ice)*Q,-2)):
        t=j*x/y
        L+=w*t/3
        M+=w*(j/y-t*t)/3
    return f*(M+L*L)

def integrate(n):
    h=c/n
    L=U=box(0)
    for i in range(n):
        x=interval(h*i,h*(i+1))
        a,b,g,d,f=data(x)
        U+=h*f/3*(1/b-1/g)
        L+=h*(data(h*(2*i+1)/2)[-1]+second(x)*h*h/24)
    return L,U

L,U=integrate(512)
a,b,g,d,f=data(box(0))
Aplus=f*L*L/(2*b)
Aminus=f*L*L/(2*g)
theta=b/(b+g)
require((b-g).lo>0,'longer icy half at 0')
odd=Aminus*(1-1/(4*theta*theta))
a,b,g,d,f=data(c)
R=2*d*L/slope
V=(Q*sea*sun(c)-203+B)/slope
cap=R/V
Cplus=f*L*L/(2*b)
Cminus=f*L*L/(2*g)
ocean=((sea-ice)*Q*sun(rstar)/gr-robin)/B
mean1=L*L*U+ocean*Cplus
mean2=L*L*U-ocean*Cminus
require(mean1.lo>0 and mean2.hi<0,'mean signs')
angular=cap/(1-c*c).sqrt()
for name,value,l,r in [
        ('Q*',Q,'297.391194823850','297.391194823851'),
        ('P*',slope,'1.02195325','1.02195326'),
        ('L',L,'4.55880479','4.55880481'),
        ('A+',Aplus,'2.19758562','2.19758563'),
        ('A-',Aminus,'2.34106384','2.34106385'),
        ('odd magnitude',odd,'.14127985','.14127986'),
        ('R',R,'18.21937320','18.21937323'),
        ('V',V,'113.64261121','113.64261122'),
        ('cap',cap,'.160321669','.160321671'),
        ('angular cap',angular,'.173530925','.173530926'),
        ('D+',Cplus,'3.31886655','3.31886657'),
        ('D-',Cminus,'1.76961876','1.76961878'),
        ('mean+',mean1,'6.433','6.435'),
        ('mean-',mean2,'-3.285','-3.283')]:
    require(inside(value,l,r),name)
    print(l,'<',name,'<',r)
print('PASS: constants')
