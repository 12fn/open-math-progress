# own interval certificates (mpmath.iv, 40 digits)
from mpmath import iv, mp, mpf
iv.dps=40; mp.dps=40
I=lambda s,e=None: iv.mpf(s) if e is None else iv.mpf([s,e])
def setup(a,b,mode):
    c=a+b;g=iv.sqrt(1+a*a)**3;h=iv.sqrt(1+c*c)**3
    v=a*b*b*h*(8-g)/(4*g*(h-b**3));m=b*b*c*g*(h-8)/(4*h*(g-b**3))
    w=iv.mpf(1)/4+v/h+m/g;d=(b*v-2*a)/(2+v+m)
    return v,m,(iv.mpf(1) if mode=='P' else w),(d if mode=='N' else iv.mpf(0))
def parts(a,b,mode,x,y):
    v,m,w,d=setup(a,b,mode);gx,gy=x,y-d;X=Y=iv.mpf(1);U=iv.mpf(0)
    for M,px,py in((iv.mpf(1),-1,-a),(iv.mpf(1),1,-a),(v,0,b),(m,0,iv.mpf(0))):
        ex,ey=x-px,y-py;R2=ex**2+ey**2;R=iv.sqrt(R2);k=M/w/(R2*R)
        gx-=k*ex;gy-=k*ey;X+=k*(3*ex**2/R2-1);Y+=k*(3*ey**2/R2-1);U+=3*k*ex*ey/R2
    return gx,gy,X,Y,U
def spec(X,Y,U):
    B=4-X-Y;C=X*Y-U**2;return B,C,B*B-4*C
def axis(a,b,mode,l,r):
    L=parts(a,b,mode,I(0),I(l))[1];R=parts(a,b,mode,I(0),I(r))[1]
    # split bracket for tight Hessian
    _,_,X,Y,U=parts(a,b,mode,I(0),I(l,r));S=spec(X,Y,U)
    print(mode,'F(L)<0<F(R):',L.b<0<R.a,' B,C,D lower',[mp.nstr(mpf(z.a),6) for z in S],' C upper',mp.nstr(mpf(S[1].b),6),' D upper',mp.nstr(mpf(S[2].b),6))
one=lambda s:I(s)
axis(I('0.1'),I('1.006'),'N','-1.006078','-1.006076')
axis(I('0.1'),I('1.006'),'P','-5.102711','-5.102710')
axis(I('0.1'),I('1.006'),'M (w Newton, centre at interior mass)','-1.00621','-1.0062096')
axis(I('0.1'),I('1.09'),'P','-1.3914274','-1.3914272')
axis(I('1.67735'),I('1.9'),'P','-3.4082290','-3.4082288')
axis(I('.51073612794','.51073612796'),I('1.21999999999','1.22000000001'),'P','-0.821190','-0.821176')
# off axis, Krawczyk
a,b=I('1.3'),I('1.62');x0,y0=mpf('1.63174036732'),mpf('.13707412131');e=mpf('1e-7')
gx,gy,X,Y,U=parts(a,b,'N',iv.mpf(x0),iv.mpf(y0));Xm,Ym,Um=[mpf(z.mid) for z in(X,Y,U)];dt=Xm*Ym-Um**2;A,Bb,Cc=Ym/dt,-Um/dt,Xm/dt
bx=I(x0-e,x0+e);by=I(y0-e,y0+e);_,_,X,Y,U=parts(a,b,'N',bx,by);E=I(-e,e);A,Bb,Cc=map(iv.mpf,(A,Bb,Cc))
kx=-(A*gx+Bb*gy)+(1-A*X-Bb*U)*E-(A*U+Bb*Y)*E;ky=-(Bb*gx+Cc*gy)+(1-Bb*U-Cc*Y)*E-(Bb*X+Cc*U)*E
print('off-axis Krawczyk inside:',abs(kx).b<e and abs(ky).b<e,'B,C,D lower',[mp.nstr(mpf(z.a),6) for z in spec(X,Y,U)],'masses',setup(a,b,'N')[:2])
# eq (20) sign: Phi1c = F in P
print('Phi1c(-6) =',parts(I('0.1'),I('1.006'),'P',I(0),I(-6))[1])
