"""AUDIT: independent interval check of the vertex sums (Section 3) with mpmath.iv, coded from proof.md.
Also: symbolic check of (3) and of the derivative formulas; densities of the known flows on the interval."""
from mpmath import iv, mp, mpf
import mpmath, sympy as sp, re, sys
iv.dps=30; mp.dps=30
T=[l.split() for l in open('../proof.md') if re.match(r'^4\d\d\d 4\d\d\d ',l)]
assert len(T)==11 and T[0][0]=='4532' and T[-1][1]=='4917' and all(T[i][1]==T[i+1][0] for i in range(10))
C=[l.split() for l in open('../certificate.txt') if len(l)<80 and l[0]=='4']
print('table in proof.md equals certificate headers:',T==C)
pi=iv.pi; q=lambda a,b=10000: iv.mpf(int(a))/int(b)
def atan(x): # monotone, endpoints with mpmath at 30 digits, padded
    a,b=mp.atan(mpf(x.a)),mp.atan(mpf(x.b)); return iv.mpf([a-mpf(10)**-25,b+mpf(10)**-25])
def asin(x): return atan(x/iv.sqrt(1-x*x))
d=pi/iv.sqrt(12); worst=(9e9,None); n221=9e9; seen=0; nogap=[]
SUB=60
for t in T:
    lo,hi=int(t[0]),int(t[1]); P,M,N,K,Z,B,Cc=[q(x) for x in t[2:]]
    inc={0:[(q(22,100),q(47,1000))],1:[(P,q(19,1000)),(q(42,1000),q(31,1000))],2:[(P,q(19,1000))]}
    dec={0:[(q(185,1000),q(58,1000)),(q(5,100),iv.mpf(9))],1:[(M,q(26,1000)),(N,Cc),(q(62,1000),q(42,1000)),(q(25,1000),iv.mpf(9))],2:[(Z,iv.mpf(9))]}
    assert Z.a>=0.025 and B.a>=((N-Z)*K).b and M.a>=N.b
    for m in range(SUB):
        r=iv.mpf([q(lo*SUB+(hi-lo)*m,10000*SUB).a,q(lo*SUB+(hi-lo)*(m+1),10000*SUB).b])
        # mean value form of A,G,e,f (plain interval evaluation is too loose for the near-tight counts)
        def vals(r):
            A=2*asin(1/(1+r)); G=pi/2-asin(r/(1+r))
            return A,G,(pi-(1-r*r)*A)/2-d*iv.sqrt(r*(2+r)),pi/2-(1-r*r)*G-d*r*iv.sqrt(1+2*r)
        A,G,_,_=vals(r); w=iv.sqrt(1+2*r); z=iv.sqrt(r*(2+r)); A1=-2/((1+r)*z); G1=-1/((1+r)*w)
        ders=(A1,G1,r*A-(1-r*r)*A1/2-d*(1+r)/z,2*r*G-(1-r*r)*G1-d*(w+r/w)); c0=iv.mpf(r.mid)
        A,G,e,f=[v+dv*(r-c0) for v,dv in zip(vals(c0),ders)]
        assert e.a>0 and f.a>0 and e.b<.0116 and f.b/2<.0116 and A.a>(pi/3).b and G.a>(pi/3).b
        for n in range(3,11):
            for i in range(n+1):
                for j in range(0,n-i+1,2):
                    k=n-i-j
                    if i and k and not j or i+j==0: continue
                    L=i*e+j*f/2+(i+j)*q(1,10**6); Ds=2*pi-i*A-j*G-k*pi/3; seen+=1
                    if (i,j,k)==(2,2,1):
                        D=-Ds; assert D.a>0 and D.b<1
                        assert Cc.a>=L.b and (N*D).a>=L.b and q(58,1000).a>=L.b and N.b<=.185
                        x=D.b; h=K*2*r*(2*iv.cos(pi/3-iv.mpf(x))-1); assert h.a>=x
                        n221=min(n221,float(((N*D)/L).a),float((h/x).a)); continue
                    assert Ds.a>0 or Ds.b<0,(i,j,k,r)
                    rows=inc if Ds.a>0 else dec; ab=Ds if Ds.a>0 else -Ds
                    for h,cnt in enumerate((i,j,k)):
                        if cnt:
                            b=max((float(min((s*ab/L).a,(c/L).a)) for s,c in rows[h])); assert b>=1,(i,j,k,h,b,r)
                            if b<worst[0]: worst=(b,(i,j,k),h,float(r.mid))
print('vertex checks',seen,'worst ratio (must be >=1)',worst,'221 ratio',n221)
# what a single common slope for increase and decrease / small wedge would need: (2,2,1) versus (1,2,2) at .48
r=iv.mpf('0.48');A=2*asin(1/(1+r)); G=pi/2-asin(r/(1+r))
for c in [(2,2,1),(1,2,2),(1,4,0),(3,2,0),(4,0,0)]: print('r=.48',c,'2pi-tight sum',float((2*pi-c[0]*A-c[1]*G-c[2]*pi/3).mid))
# symbolic
a,b,c,x,y,z,s=sp.symbols('a b c x y z s',positive=True)
ox=(a**2+(y+s)**2-(z+s)**2)/(2*a);X=(a**2+c**2-b**2)/(2*a);l=y+z
lhs=a*(2*c**2-4*ox*X-2*((x+s)**2-(y+s)**2))  # = 2 T D since 2*oy*Y=c^2-2 ox X-(x+s)^2+(y+s)^2, Y=T/(2a)
rhs=a*(b**2+c**2-a**2+y**2+z**2-2*x**2+2*s*(l-2*x)+(l+2*s)*(y-z)*(b**2-c**2)/a**2)
print('formula (3) residual:',sp.simplify(lhs-rhs))
F=(a+b+c)*(b+c-a)*(c+a-b)*(a+b-c);TT=sp.sqrt(F)
th=lambda p,q_,w:sp.acos((q_**2+w**2-p**2)/(2*q_*w))
for name,e1,e2 in [('S',TT/4,a*(b*b+c*c-a*a)/2),('ti',th(a,b,c),2*a),('tj',th(b,c,a),(c*c-a*a-b*b)/a),('tk',th(c,a,b),(b*b-a*a-c*c)/a)]:
    v={a:sp.Rational(23,10),b:sp.Rational(19,10),c:sp.Rational(17,10)}; print('T*d/da',name,'residual',sp.N((TT*sp.diff(e1,a)-e2).subs(v),20))
# flows from Fernique's lower_bound.sage, reimplemented (float)
from math import sqrt,hypot,pi as Pi
def stick(p,q_,r3):
    l=hypot(q_[0]-p[0],q_[1]-p[1]);ca=((p[2]+r3)**2+l*l-(q_[2]+r3)**2)/(2*(p[2]+r3)*l);sa=sqrt(1-ca*ca);dx,dy=q_[0]-p[0],q_[1]-p[1]
    return (p[0]+(ca*dx-sa*dy)*(p[2]+r3)/l,p[1]+(sa*dx+ca*dy)*(p[2]+r3)/l,r3)
cr=lambda p,q_:p[0]*q_[1]-p[1]*q_[0]
def f841(r): d0=(0,0,1);d1=(2,0,1);d2=stick(d0,d1,r);d3=stick(d2,d1,1);d4=stick(d2,d3,1);return Pi*(1+r*r)/(cr(d1,d3)/2+cr(d3,d4)/2)
def f873(r): d0=(0,0,1);d1=(2,0,1);d2=stick(d0,d1,r);d3=stick(d0,d2,r);d4=stick(d3,d2,1);return Pi*(1+2*r*r)/cr(d1,d4)
def f2(r):
    d0=(0,0,1);d1=(1+r,0,r);d2=stick(d0,d1,r);d3=stick(d2,d1,r);d4=stick(d2,d3,1);d5=stick(d3,d1,1);d6=stick(d4,d5,1);d7=stick(d0,d4,1)
    return Pi*(3+3*r*r)/(d6[0]*(d7[1]-d5[1])-d6[1]*(d7[0]-d5[0]))
def f5(r):
    d0=(0,0,r);d1=(2*r,0,r);d2=stick(d0,d1,r);d3=stick(d0,d2,r);d4=stick(d2,d1,1);d5=stick(d3,d2,1);return Pi*(2+7*r*r)/(2*d4[0]*(d4[1]+d5[1]))
def f96(r): return Pi*(6*r*r+1)*sqrt(max(0,47*r**4+84*r**3+54*r*r+12*r+3-(7*r**3+13*r*r+9*r+3)*sqrt(max(0,45*r*r-6*r-3))))/(sqrt(6)*(r**4+12*r*r+12*r+3))
def f9cba(r):
    d0=(0,0,1);d1=(1+r,0,r);d2=stick(d0,d1,r);d3=stick(d2,d1,1);d4=stick(d0,d2,r);d5=stick(d2,d3,r)
    # d6: + branch is the overlap-free one, see flow9cba.log
    p,q_=d4,d5;l=hypot(q_[0]-p[0],q_[1]-p[1]);ca=l/(4*r);sa=sqrt(1-ca*ca);dx,dy=q_[0]-p[0],q_[1]-p[1];d6=(p[0]+(ca*dx-sa*dy)*2*r/l,p[1]+(sa*dx+ca*dy)*2*r/l,r);d7=stick(d4,d6,1);return Pi*(1+4*r*r)/cr(d3,d7)
D0=Pi/sqrt(12);print('d',D0)
for nm,g in [('8-4-1',f841),('8-7-3',f873),('9-2',f2),('5-1',f5),('9-6-1',f96),('9cba',f9cba)]:
    v=[(g(.4532+.0385*i/400),.4532+.0385*i/400) for i in range(401)];print('flow',nm,'max on gap %.6f at %.4f'%max(v),'ends %.6f %.6f'%(v[0][0],v[-1][0]))
print('sanity: 8-4-1 at .4142 %.6f (known .920151)'%f841(sqrt(2)-1),' crossing check f841(.4378)-d=%.1e f873(.5165)-d=%.1e'%(f841(.4378)-D0,f873(.5165)-D0),'9-6-1 at .3492 %.6f'%f96(.3491981862))
