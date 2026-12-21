"""Exploratory only. Floating RK4 on the signed KS oscillator generates guesses for certification."""
from math import sqrt
def rhs(g,u):
    a,v,*p=u
    out=[v,-g*a-3*a**5]
    for i in (0,4,8,12):
        x,y,c,d=p[i:i+4]
        out.extend([c+2*a*a*y,d-2*a*a*x,(9*a**4-g)*x+2*a*a*d,-(g+3*a**4)*y-2*a*a*c])
    return out
def step(g,u,h):
    def inc(w,t):
        return [x+t*y for x,y in zip(u,w)]
    a=rhs(g,u)
    b=rhs(g,inc(a,h/2))
    c=rhs(g,inc(b,h/2))
    d=rhs(g,inc(c,h))
    return [x+h/6*(a1+2*b1+2*c1+d1) for x,a1,b1,c1,d1 in zip(u,a,b,c,d)]
def returns(g,apex,dt):
    h=2/g
    for _ in range(6):
        h-=(h**3+g*h-2)/(3*h*h+g)
    u=([sqrt(h),0] if apex else [0,-sqrt(2)])+[float(i==j) for i in range(4) for j in range(4)]
    k=1 if apex else 0
    for _ in range(round(3/dt)):
        v=step(g,u,dt)
        if u[k]<0<=v[k]: break
        u=v
    else: raise ValueError()
    t=0.
    for _ in range(4):
        v=step(g,u,t)
        t-=v[k]/rhs(g,v)[k]
    return h,[[-v[2+i+4*j] for j in range(4)] for i in range(4)]
def probe(g,apex=True,dt=.001,show=False):
    h,m=returns(g,apex,dt)
    if show: print("apex?",apex,"h",h,"M",*m,sep='\n')
    for i,j in ((0,3),(1,2)):
        a,b,c,d=m[i][i],m[i][j],m[j][i],m[j][j]
        s=((a+d)-sqrt((a-d)**2+4*b*c))/2
        if show: print("S",s,a+d-s,"slope",(s-a)/b)
    return s-1/sqrt(2)
def locate():
    g=4.52
    for dt in (.003,.001,.0003):
        for _ in range(2):
            df=(probe(g+.0001,dt=dt)-probe(g-.0001,dt=dt))/.0002
            g-=probe(g,dt=dt)/df
        print("gamma, dS/dgamma",g,df)
    for p in True,False: probe(g,p,dt=dt,show=True)
    return returns(g,True,dt)[0]

def to_collision(h):
    g=2/h-h*h
    u=[sqrt(h),0]+[float(i==j) for i in range(4) for j in range(4)]
    dt=0.0005
    while u[0]>0:
        u=step(g,u,dt)
    t=0
    for _ in range(5):
        v=step(g,u,t)
        t-=v[0]/v[1]
    return [v[2+i+4*j] for i in range(4) for j in range(4)]

def export(guess):
    center=round(10**13*guess)
    h=center/10**13
    d=.00001
    f=to_collision(h)
    df=[(a-b)/(2*d) for a,b in zip(to_collision(h+d),to_collision(h-d))]
    print(f,df)
    with open("certificate.txt","w") as out:
        print(center-1,center+1,file=out)
        for v in (f,df):
            for i in range(0,16,4):
                print(*(round(w*10**5) for w in v[i:i+4]),file=out)
if __name__=="__main__": export(locate())
