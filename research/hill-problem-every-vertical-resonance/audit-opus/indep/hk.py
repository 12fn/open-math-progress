import ctypes, numpy as np
L=np.longdouble
lib=ctypes.CDLL('./flow.so')
P=np.ctypeslib.ndpointer(dtype=L)
lib.passages.argtypes=[P,P,ctypes.c_int,P,ctypes.c_int]
lib.flowfix.argtypes=[P,P,P,ctypes.c_int,P]
pi=L('3.14159265358979323846264338327950288419716939937510')
def g_of(h): return 2/h-h*h
def h_of_e(e): return (2*e*e)**(L(1)/3)
def e_of_h(h): return h**L(1.5)/np.sqrt(L(2))
def liftP(e,X):
    """scaled section coords X=(B/sqrt h, c/sqrt2) -> KS state at P (a>0, v imaginary)"""
    h=h_of_e(e); sh=np.sqrt(h); s2=np.sqrt(L(2)); g=g_of(h)
    br,bi,cr,ci=X[0]*sh,X[1]*sh,X[2]*s2,X[3]*s2
    J=br*ci-bi*cr   # Im(conj b c); constraint a*vi + J=0
    a=sh
    for _ in range(60):
        def K(a):
            vi=-J/a; r=a*a+br*br+bi*bi; x=2*a*br; l=J-a*vi
            return (vi*vi+cr*cr+ci*ci)/2-1+g*r/2+r**3/2-L(1.5)*r*x*x-r*l
        d=L(10)**-14; f=K(a); fp=(K(a+d)-K(a-d))/(2*d); da=f/fp; a=a-da
        if abs(da)<L(10)**-33: break
    return np.array([a,0,br,bi,0,-J/a,cr,ci,0],dtype=L)
def liftC(e,X):
    h=h_of_e(e); sh=np.sqrt(h); s2=np.sqrt(L(2)); g=g_of(h)
    br,bi,cr,ci=X[0]*sh,X[1]*sh,X[2]*s2,X[3]*s2
    J=br*ci-bi*cr
    v=-s2
    for _ in range(60):
        def K(v):
            et=J/v; r=et*et+br*br+bi*bi; x=2*et*bi; l=J+et*v   # Im(conj a v), a=i et -> -et v ; l=J-(-et v)
            return (v*v+cr*cr+ci*ci)/2-1+g*r/2+r**3/2-L(1.5)*r*x*x-r*l
        d=L(10)**-14; f=K(v); fp=(K(v+d)-K(v-d))/(2*d); dv=f/fp; v=v-dv
        if abs(dv)<L(10)**-33: break
    return np.array([0,J/v,br,bi,v,0,cr,ci,0],dtype=L)
def proj(e,y,kind):
    h=h_of_e(e); sh=np.sqrt(h); s2=np.sqrt(L(2))
    a=(y[0],y[1]); v=(y[4],y[5])
    if kind=='P': n=np.sqrt(a[0]**2+a[1]**2); p=(a[0]/n,-a[1]/n)
    else: n=np.sqrt(v[0]**2+v[1]**2); p=(-v[0]/n,v[1]/n)
    def m(q): return (q[0]*p[0]-q[1]*p[1], q[0]*p[1]+q[1]*p[0])
    b=m((y[2],y[3])); c=m((y[6],y[7]))
    return np.array([b[0]/sh,b[1]/sh,c[0]/s2,c[1]/s2],dtype=L)
def run(e,X,n,start='P'):
    y=(liftP if start=='P' else liftC)(e,X)
    out=np.zeros((n,9),dtype=L)
    k=lib.passages(y,np.array([g_of(h_of_e(e))],dtype=L),n,out,0); assert k==n
    return y,out
other={'P':'C','C':'P'}
def half(e,X,n,start='P'):
    """n half transfers; returns section coords at end"""
    y,out=run(e,X,n,start); return proj(e,out[-1],start if n%2==0 else other[start])
def lin(fn,d=L(10)**-9):
    c=[]
    for j in range(4):
        E=np.zeros(4,dtype=L);E[j]=d
        c.append((8*(fn(E)-fn(-E))-(fn(2*E)-fn(-2*E)))/(12*d))
    return np.array(c).T
def FM(e): return lin(lambda X:half(e,X,1)), lin(lambda X:half(e,X,2))
def Om(x,y): return x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1]
Rm=np.array([1,-1,-1,1],dtype=L)
def modes(e,M=None):
    """returns for sigma, tau: v, x, y with r(t)=x cos t+y sin t -> t+theta under M, |Om(x,y)|<->unnormalised as in proof"""
    if M is None: M=FM(e)[1]
    m=(M[0,0]+M[3,3])/2; g=(M[0,0]-M[3,3])/2; D=g*g+M[0,3]*M[3,0]
    r=np.sqrt(D); vs=[m-r,m+r]; res=[]
    for i,v in enumerate(vs):
        k=(v-M[0,0])/M[0,3]
        Pv=np.array([1,0,0,k],dtype=L)
        N=M@Pv-v*Pv     # = b N, minus line
        # normalise as proof: x=sqrt|c| P,y=sgn b sqrt|b| N, N=(0,1,k',0); b=N[1]
        b=N[1]; c=(v*v-1)/b
        x=np.sqrt(abs(c))*Pv; y=np.sign(b)*np.sqrt(abs(b))*N/b
        res.append((v,x,y,b,c,k))
    return res
def Vq(e,M,xi,s=L(10)**-7):
    """quartic of first return P->P at xi, from nonlinear cubic part"""
    def c3(s):
        f=lambda X:half(e,X,2)
        return ((f(s*xi)-f(-s*xi))/2-s*(M@xi))/s**3
    # need s^3 >> eps: use s~1e-4 with Richardson
    s=L(10)**-4
    # eliminate linear error in M exactly by combination: use odd part at s,2s,3s
    f=lambda t:(half(e,t*xi,2)-half(e,-t*xi,2))/2
    a,b,c,d=f(s),f(2*s),f(3*s),f(4*s)
    # fit c1 s+c3 s^3+c5 s^5+c7 s^7
    A=np.array([[L(j)**p for p in (1,3,5,7)] for j in (1,2,3,4)],dtype=L)
    co=solve(A,np.array([a,b,c,d]))
    C3=co[1]/s**3
    return Om(C3,M@xi)/4
def solve(A,B):
    A=A.copy();B=B.copy();n=len(A)
    for i in range(n):
        p=i+int(np.argmax(abs(A[i:,i])));A[[i,p]]=A[[p,i]];B[[i,p]]=B[[p,i]]
        for j in range(n):
            if j!=i:
                f=A[j,i]/A[i,i];A[j]=A[j]-f*A[i];B[j]=B[j]-f*B[i]
    return np.array([B[i]/A[i,i] for i in range(n)])
def ABC(e,M=None,md=None,n=6):
    if M is None:M=FM(e)[1]
    if md is None: md=modes(e,M)
    (v1,x,y,*_),(v2,z,w,*_)=md
    def avg1(a,b):
        t=[2*pi*j/n for j in range(n)]
        s=0
        for t1 in t:
            for t2 in t:
                s=s+Vq(e,M,a*(x*np.cos(t1)+y*np.sin(t1))+b*(z*np.cos(t2)+w*np.sin(t2)))
        return s/n**2
    A=avg1(L(1),L(0));C=avg1(L(0),L(1));f=avg1(L(1),L(1))
    return A,f-A-C,C
def weights(e,md=None):
    d=L(10)**-6
    mp=[modes(e+j*d) for j in (-2,-1,1,2)]
    md=md or modes(e)
    out=[]
    for i in (0,1):
        th=[np.arccos(m[i][0]) for m in mp]
        dth=(th[0]-8*th[1]+8*th[2]-th[3])/(12*d)
        out.append(dth*Om(md[i][1],md[i][2]))
    return out
