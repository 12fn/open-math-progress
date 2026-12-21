from models import *

def blocks(F):
    R=[1,-1,-1,1];J=[1,1,-1,-1]
    G=[[F[j^2][i^2]*(R[i]*R[j]*J[i]*J[j]) for j in range(4)] for i in range(4)]
    def block(A,B):
        return [-(A[i][0]*B[0][j]+A[i][1]*B[1][j]+A[i][2]*B[2][j]+A[i][3]*B[3][j]) for i in (0,3) for j in (0,3)]
    return block(G,F),block(F,G)
def factors(mode,p,F):
    (a,m,j,d),(u,n,k,v)=blocks(F)
    b=(a+d)*a.const(Q(1,2));g=a-b
    c=g*g+m*j
    f=p if mode else p.const(1)
    r=p.const(2) if mode else p*2
    plus=(f-b)*(f-b)-c;minus=(f+b)*(f+b)-c
    L=f*c.diff()-f.diff()*c*2
    T=(f*b.diff()-f.diff()*b)*2
    D=L*L-c*T*T
    U=f*f-b*b-c;V=b*2
    A=L*L+c*T*T;B=L*T*2
    R=A*U+B*V*c
    W=A*V+B*U
    def wr(x,y):return c*(x*y.diff()-x.diff()*y)*2+c.diff()*x*y
    H=wr(L,T)*plus*minus*2+D*wr(U,V)
    tests={'c':c,'+':plus,'-':minus,'m':m,'n':n,'j+':m*r*r+g*r*2-j,'j-':m*r*r-g*r*2-j,'k':k,
           'D':D,'R':R,'W':W,'H':H}
    return tests,dict(b=b,g=g,a=a,u=u,f=f,L=L,T=T,U=U,V=V)
orders=dict(zip(('c','+','-','m','n','j+','j-','k','D','R','W','H'),(6,4,0,3,3,3,3,3,8,10,8,15)))
def build(i):
    mode,p,F=interpolate(i)
    t,other=factors(mode,p,F)
    if i==0:t={k:v.strip(orders[k]) for k,v in t.items()}
    return t,other

