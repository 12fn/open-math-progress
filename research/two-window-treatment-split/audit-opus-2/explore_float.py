# Referee's floating-point exploration (written before opening the author's programs). Not a proof.
# e(D) by RK4 in logarithms; unbounded fast windows handled with the integrated loss variable.
import numpy as np
def run(D1,D2,r,g,al,be,n0,T,l=0.02,K=1.0,h=0.02,ns=16):
    x=np.log(n0[0])*np.ones_like(D1); y=np.log(n0[1])*np.ones_like(D1)
    def F(x,y,k1,k2):
        n1=np.exp(x);n2=np.exp(y);q=1-(n1+n2)/K
        return r[0]*q-g[0]+g[1]*n2/n1-k1, r[1]*q-g[1]+g[0]*n1/n2-k2
    def step(x,y,h,ks):
        (a0,b0),(a1,b1),(a2,b2)=ks
        p=F(x,y,a0,b0);q=F(x+h/2*p[0],y+h/2*p[1],a1,b1);s=F(x+h/2*q[0],y+h/2*q[1],a1,b1);t=F(x+h*s[0],y+h*s[1],a2,b2)
        return x+h/6*(p[0]+2*q[0]+2*s[0]+t[0]), y+h/6*(p[1]+2*q[1]+2*s[1]+t[1])
    def window(x,y,D):
        a=D/l;hh=l/ns;f=lambda s:(al[0]*a+2*be[0]*a*a*s,al[1]*a+2*be[1]*a*a*s)
        for i in range(ns): x,y=step(x,y,hh,(f(i*hh),f((i+.5)*hh),f((i+1)*hh)))
        return x,y
    def gap(x,y,L):
        m=max(4,int(np.ceil(L/h)))
        for i in range(m): x,y=step(x,y,L/m,((0,0),)*3)
        return x,y
    x,y=window(x,y,D1);x,y=gap(x,y,1-l);x,y=window(x,y,D2);x,y=gap(x,y,T-1-l)
    return np.exp(x),np.exp(y)
def scan(par,p,T,Dm=3.0,M=61,h=0.02):
    v=np.linspace(0,Dm,M);X,Y=np.meshgrid(v,v,indexing='ij');ok=X+Y<=Dm+1e-12
    n1,n2=run(X,Y,*par,T,h=h);e=p[0]*n1+p[1]*n2;e=np.where(ok,e,np.inf)
    i=np.unravel_index(np.argmin(e),e.shape)
    bd=(X==0)|(Y==0)|(abs(X+Y-Dm)<1e-9)
    return v[i[0]],v[i[1]],e.min(),np.where(bd&ok,e,np.inf).min()
if __name__=="__main__":
    ex=((.04,.34),(.001,.1),(.003,.05),(.11,.0003),(100/101,1/101))
    print("author example",scan(ex,(0,1),2.0,M=121))
    for p1 in (1e-5,5e-5,9e-5,1.6e-4,3e-4,1e-3): print(p1,scan(ex,(p1,1),2.0,M=121))
    # weights (1,1): limit construction of the audit
    for a2 in (.002,.005,.01,.02):
        for n2 in (.15,.2,.22,.25):
            ex2=((1e-4,.33),(1e-4,1e-4),(1e-4,a2),(.1,1e-4),(.5,n2))
            print("w11",a2,n2,scan(ex2,(1,1),31.0,M=61,h=.1))
