# Referee code, written before opening any author script. mpmath 50 digits + own rational intervals.
from mpmath import mp, mpf, matrix, eig, sqrt, findroot, mpc
import sympy as sp
mp.dps=50
def acc(P,M,q,skip=None):
    ax=ay=mpf(0)
    for k,(p,m) in enumerate(zip(P,M)):
        if k==skip: continue
        dx,dy=p[0]-q[0],p[1]-q[1]; r3=sqrt(dx*dx+dy*dy)**3
        ax+=m*dx/r3; ay+=m*dy/r3
    return ax,ay
def solve(a,b):
    # masses from Newton only: unknown v,m,w,d ; linear system: A_i + w(P_i) = w C0 = (0,D)
    a,b=mpf(a),mpf(b); P=[(-1,-a),(0,b),(1,-a),(0,0)]
    # unknowns v,m,w,D : right x, right y, top y, inner y
    c=a+b; h=sqrt(1+c*c)**3; g=sqrt(1+a*a)**3
    A=matrix([[-1/h,-1/g,1,0],[c/h,a/g,-a,-1],[0,-1/b**2,b,-1],[1/b**2,0,0,-1]])
    B=matrix([mpf(1)/4,0,2*c/h,2*a/g])
    v,m,w,D=mp.lu_solve(A,B)
    M=[mpf(1),v,mpf(1),m]; com=(b*v-2*a)/(2+v+m)
    res=max(abs(x) for i in range(4) for x in [acc(P,M,P[i],i)[0]+w*P[i][0], acc(P,M,P[i],i)[1]+w*(P[i][1]-com)])
    return P,M,v,m,w,D,com,res
def hess(P,M,w,q):
    X=Y=mpf(1);U=mpf(0)
    for p,mm in zip(P,M):
        ex,ey=q[0]-p[0],q[1]-p[1]; r=sqrt(ex*ex+ey*ey)
        X+=mm/w*(3*ex*ex/r**5-1/r**3); Y+=mm/w*(3*ey*ey/r**5-1/r**3); U+=mm/w*3*ex*ey/r**5
    return X,Y,U
def eigs(X,Y,U):
    A=matrix([[0,0,1,0],[0,0,0,1],[X,U,0,2],[U,Y,-2,0]])
    E,_=eig(A); return E
def grad(P,M,w,d,q):
    ax,ay=acc(P,M,q); return q[0]+ax/w, q[1]-d+ay/w
if __name__=='__main__':
    a,b=mpf(1)/10,mpf(1006)/1000
    P,M,v,m,w,D,d,res=solve(a,b)
    c=a+b;f1=sqrt(1+c*c)**3;f2=sqrt(1+a*a)**3
    print('v,m,w,d',*[mp.nstr(z,15) for z in(v,m,w,d)],'rel.eq residual',mp.nstr(res,3))
    print('paper (5):',mp.nstr(a*b*b*f1*(f2-8)/(4*f2*(b**3-f1)),15),mp.nstr(b*b*c*f2*(f1-8)/(4*f1*(f2-b**3)),15))
    print('region (6):',a<1/sqrt(3), sqrt(1+a*a)<b<sqrt(3)-a, 'r=',mp.nstr(sqrt(1+a*a),10),'t=',mp.nstr((b-sqrt(1+a*a))/(sqrt(3)-a-sqrt(1+a*a)),8))
    for name,W,dd,y0 in (('N',w,d,-1.0),('P',mpf(1),mpf(0),-5.1),('mixed: w Newton, centre at origin',w,mpf(0),-1.0)):
        y=findroot(lambda y:grad(P,M,W,dd,(mpf(0),y))[1],y0)
        X,Y,U=hess(P,M,W,(mpf(0),y)); E=eigs(X,Y,U)
        print(name,'y=',mp.nstr(y,15),'grad',[mp.nstr(z,3) for z in grad(P,M,W,dd,(mpf(0),y))],'X,Y,U',*[mp.nstr(z,10) for z in(X,Y,U)])
        BB=4-X-Y;C=X*Y-U*U; print('   B,C,Disc',*[mp.nstr(z,10) for z in(BB,C,BB*BB-4*C)]); print('   eig',[mp.nstr(e,10) for e in E])
    # Table rows, printed system
    for aa,bb,q in ((1.67735,1.9,(0,-3.408225)),(1.67735,.5,(1.287412,-2.246649)),(1.0,.75,(-.29091,.156697)),(1.0,1.3,(-.556749,.598284)),(.1,1.09,(0,-1.391427)),(.1,1.09,(.5455,-.04845)),
                    (.99,1.355,(-1.748638,.781904)),(.1,1.63,(0,.075206))):
        P,M,v,m,w,D,d,res=solve(repr(aa),repr(bb))
        out=[]
        for W,dd in((mpf(1),mpf(0)),(w,d)):
            try:
                if q[0]==0:
                    y=findroot(lambda y:grad(P,M,W,dd,(mpf(0),y))[1],q[1]); s=(mpf(0),y)
                else:
                    s=findroot(lambda x,y:grad(P,M,W,dd,(x,y)),q); s=(s[0],s[1])
                X,Y,U=hess(P,M,W,s); out.append((mp.nstr(s[0],7),mp.nstr(s[1],7),[mp.nstr(e,6) for e in eigs(X,Y,U)]))
            except Exception as e: out.append(str(e)[:40])
        print(aa,bb,'v,m,w',mp.nstr(v,6),mp.nstr(m,6),mp.nstr(w,6),'\n   P',out[0],'\n   N',out[1])
