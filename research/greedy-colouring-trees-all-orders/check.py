"""Second check of the computer part of PROOF.md (greedy colouring of trees, first two colour classes). The proof rests on the programs in rigorous/.
usage: python3 check.py [short]      needs numpy only; reads constants.json, certificate.json and thresholds.txt from its own folder.
Every claim is an inequality between a computed number and 0. All data are double precision numbers with an a priori
error bound (Section 10 of PROOF.md); the reserves EPS and SL cover it. 'short' checks a fifth of the deletion rules.
Part 0 is a self-test: the bounds of this program are compared with a second, plain evaluation on another grid."""
import numpy as np, math, json, itertools, os, sys, time
from functools import lru_cache
from fractions import Fraction as Fr
HERE=os.path.dirname(os.path.abspath(__file__)); T0=time.time(); SHORT='short' in sys.argv[1:]; FAIL=[]
def say(*a): print('[%5.0f s]'%(time.time()-T0),*a,flush=True)
def need(cond,txt):
    if not cond: FAIL.append(txt); say('FAILED:',txt)
L=math.exp(-2); SL=1e-4; EPS=2e-5; TGT=2e-4      # reserve for all numerical errors; required margin of every rule; SL: reserve for D''/2 in the first cell
# ------------------------------------------------------------------ trees: sorted tuples of child trees
def path(j):
    r=()
    for _ in range(j-1): r=(r,)
    return r
def thr(j,e):
    for _ in range(j): e=(e,)
    return e
def nd(*c): return tuple(sorted(c))
def parse(s):
    """'(()(()))' -> nested tuples"""
    st_=[[]]
    for ch in s:
        if ch=='(': st_.append([])
        else: c=tuple(sorted(st_.pop())); st_[-1].append(c)
    return st_[0][0]
@lru_cache(None)
def size(t): return 1+sum(map(size,t))
@lru_cache(None)
def leaves(t): return 1 if not t else sum(map(leaves,t))
CT=json.load(open(os.path.join(HERE,'certificate.json'))); EX=[parse(s) for s in CT['exceptional']]; EXS=set(EX); J=CT['J']   # exceptional trees; longest thread
@lru_cache(None)
def nonE(t): return sum(map(nonE,t))+(1 if len(t)>=2 and t not in EXS else 0)
ARMS=[path(j) for j in range(1,J+2)]+[thr(j,e) for e in EX for j in range(J+1)]
# ------------------------------------------------------------------ Part 1: the constants
KC=(2,3,5,8,14);KD=(1,2);KE=(1,2,4,7); NAMES=[(q,k) for q,K in (('c+',KC),('c-',KC),('d+',KD),('d-',KD),('e+',KE),('e-',KE)) for k in K]; IX={n:i for i,n in enumerate(NAMES)}
CO=json.load(open(os.path.join(HERE,'constants.json'))); TS=np.array(CO['t']);CV=np.array(CO['C']);GX=np.array(CO['g']); KAP=np.array(CO['kappa']); GAM=CO['gamma']; HINT=CO.get('hint'); RES=1e-9
NZ=300; ZE=np.arange(1,NZ+1)/NZ; ZL=np.arange(0,NZ)/NZ; WZ={k:ZE**k-ZL**k for k in range(1,16)}
def psi(th,eta):
    g=np.log1p(eta)/eta; y=th*g; return np.where(y<1,(-np.log(np.minimum(y,1))-1)/g+th,0.)
def Psi_up(k,p,vt,t):
    """upper bound of int_0^1 k z^(k-1) psi(vt z^p,t(1-z)/(1-t)) dz; psi decreases in z: left end points; first cell in closed form"""
    z=ZL[1:]; s=float(WZ[k][1:]@np.maximum(psi(vt*z**p,t*(1-z)/(1-t)),0)); eta=t/(1-t); g=math.log1p(eta)/eta; z1=1/NZ
    if p>0: s+=max(0.,z1**k*((-math.log(vt*g)+p*math.log(1/z1)+p/k-1)/g+vt*z1**p))
    else: s+=z1**k*max(0.,float(psi(np.array(vt),np.array(eta))))
    return s*(1+RES)
def reps(q,k):
    o='-' if q[1]=='+' else '+'
    if q[0]=='c': return [(IX['c'+o,k2],k2,k+2-k2) for k2 in KC if k2<=k+2]
    if q[0]=='e': return [(IX['c'+o,k2],k2,k+1-k2) for k2 in KC if k2<=k+1]
    A=[(IX['d'+o,k2],k2,k+1-k2) for k2 in KD if k2<=k+1]; B=[(IX[q2,k2],k2,k+1-k2) for q2,K in (('e'+q[1],KE),('c'+q[1],KC)) for k2 in K if k2<=k+1]
    return [(x,y,z) for x in A for y in B for z in (.2,.35,.45,.55,.65,.8,.9)]
REP=[reps(*n) for n in NAMES]
def cell_ok(i,g,ta,tb,ca,cb,small=False):
    """differential inequality of function i on [ta,tb], c_i(t)=cb[i](tb/t)^g. small: t<=tb arbitrary, all exponents equal"""
    q,k=NAMES[i]; sg=1. if q[1]=='+' else -1.; vb=cb[i];va=ca[i]; one=sg/vb if sg>0 else (0. if small else sg/va)
    if q[0]!='c' and g<1: return False
    m=2 if q[0]=='c' else 1
    for r_ in REP[i]:
        if q[0] in 'ce':
            a,k2,p=r_; r=max(ca[a]/va,cb[a]/vb); rhs=one+r*Psi_up(k2,p,(k+g)/(k2*r),tb)
            if q[0]=='e': rhs=max(0,rhs)
            if (g-m)/(k+m)>=rhs+RES*(1+abs(rhs)): return True
        else:
            (a,k1,p1),(b,k2,p2),z=r_; r1=max(ca[a]/va,cb[a]/vb);r2=max(ca[b]/va,cb[b]/vb); P1=r1*Psi_up(k1,p1,z*(k+g)/(k1*r1),tb)
            if one+P1+(1-z)*(k+g)/(k+1)>(g-1)/(k+1): continue
            P2=r2*Psi_up(k2,p2,(1-z)*(k+g)/(k2*r2),tb); rhs=max(P1+P2,one+P1+(1-z)*(k+g)/(k+1))
            if (g-1)/(k+1)>=rhs+RES*(1+abs(rhs)): return True
    return False
def start_ok(e0):
    """c_i=kappa_i(1-t) on [1-e0,1): closed forms, worst case eps=e0"""
    Lg=math.log(1/e0)
    def ap(ka,k2,p,kap):
        v=kap*Lg*(1-e0)/(k2*ka)
        return 1e9 if v<=1 else (ka*p/(k2*Lg)*v**(-k2/p) if p>0 else 0.)
    for i,(q,k) in enumerate(NAMES):
        sg=1. if q[1]=='+' else -1.; kp=KAP[i]; m=2 if q[0]=='c' else 1; good=False
        for r_ in REP[i]:
            if q[0] in 'ce': a,k2,p=r_; rhs=max(sg+ap(KAP[a],k2,p,kp),0)
            else: (a,k1,p1),(b,k2,p2),z=r_; P1=ap(KAP[a],k1,p1,z*kp); rhs=max(P1+ap(KAP[b],k2,p2,(1-z)*kp),sg+P1+(1-z)*kp*(1+k*e0)/(k+1))
            if kp*(1-(m+1)*e0)/(k+m)>=rhs*(1+1e-6)+1e-9: good=True;break
        if not good: return False
    return True
def part1():
    need(start_ok(1-TS[0]),'constants near t=1'); need(np.allclose(CV[0],KAP*(1-TS[0]),rtol=1e-12),'start values'); bad=0
    for n in range(len(TS)-1):
        ta,tb=TS[n+1],TS[n]; cb=CV[n]; ca=cb*(tb/ta)**GX[n]
        if not np.allclose(ca,CV[n+1],rtol=1e-11): bad+=1
        bad+=sum(not cell_ok(i,GX[n][i],ta,tb,ca,cb) for i in range(len(NAMES)))
    need(bad==0,'constants: %d inequalities'%bad); need(GX.min()>1 and GAM>1 and KAP.min()>0,'every constant decreases in t'); need(2<GAM<3 and all(cell_ok(i,GAM,TS[-1],TS[-1],CV[-1],CV[-1],True) for i in range(len(NAMES))),'constants for small t')
    say('part 1: constants verified on',len(TS)-1,'cells for',len(NAMES),'functions; exponent for small t %.4f, smallest exponent %.4f'%(GAM,GX.min()))
def cfun(i,s):
    """constant number i at the point s; for a tuple of numbers the largest one"""
    if isinstance(i,tuple): return max(cfun(x,s) for x in i)
    if s>=TS[0]: return KAP[i]*(1-s)
    n=min(max(int(np.searchsorted(-TS,-s,side='right'))-1,0),len(TS)-2); return CV[n+1,i]*(TS[n+1]/s)**GX[n,i]
# ------------------------------------------------------------------ grid: cells with 12 Gauss nodes
SMIN=float(TS[-1]); NN=12; ED=np.r_[0,np.geomspace(SMIN,.2,86),np.linspace(.2,1,57)[1:]]; NC=len(ED)-1; H=np.diff(ED); AR=np.arange(NC)
gx_,gw_=np.polynomial.legendre.leggauss(NN); gx_=(gx_+1)/2;gw_=gw_/2; T=ED[:-1,None]+H[:,None]*gx_; WQ=H[:,None]*gw_
def matrices():
    """exact rational arithmetic with the double precision nodes, rounded at the end.
    QI: int_0^x of the interpolant at the nodes; BE: its Bernstein coefficients; D2: Bernstein coefficients of its second derivative (cell length 1)"""
    X=[Fr(float(x)) for x in gx_]; VI=[[None]*NN for _ in X]
    for j in range(NN):
        p=[Fr(1)];d=Fr(1)
        for i in range(NN):
            if i!=j: p=[(p[k-1] if k>0 else 0)-X[i]*(p[k] if k<len(p) else 0) for k in range(len(p)+1)]; d*=X[j]-X[i]
        for k in range(NN): VI[k][j]=p[k]/d
    R=range(NN); C=math.comb; f=lambda A:np.array([[float(x) for x in r] for r in A])
    return (f([[sum(X[r]**(k+1)/(k+1)*VI[k][j] for k in R) for j in R] for r in R]),f([[sum(Fr(C(i,k),C(NN-1,k))*VI[k][j] for k in range(i+1)) for j in R] for i in R]),
            f([[sum(Fr(C(i,k-2),C(NN-3,k-2))*k*(k-1)*VI[k][j] for k in range(2,i+3)) for j in R] for i in range(NN-2)]),np.array([float(sum(Fr(1,k+1)*VI[k][j] for k in R)) for j in R]))
QI,BE,D2,gw_=matrices(); WQ=H[:,None]*gw_
def cum(f): c=(f*WQ).sum(1); return np.r_[0,np.cumsum(c)][:-1,None]+H[:,None]*(f@QI.T)
def cumend(f): return float((f*WQ).sum())
hi=lambda f:(f@BE.T).max(1); lo=lambda f:(f@BE.T).min(1)
def prods(v):
    n=len(v); pre=[np.ones_like(T)]
    for x in v: pre.append(pre[-1]*x)
    suf=np.ones_like(T); out=[None]*n
    for i in range(n-1,-1,-1): out[i]=pre[i]*suf; suf=suf*v[i]
    return pre[-1],out
class O: pass
# ---- a priori errors (Section 10). m*: bounds at complex distance <= RAD from [0,1]; e*: errors of the stored numbers at the nodes; f*: the same in the first cell; w*: largest stored value
RAD=.06; CN=2.**NN*math.factorial(NN)**2/math.factorial(2*NN); EC=CN*(H/2)**NN/RAD**NN; EB=float(H@EC)*1.001; ECM=float(EC.max()); UR=2.**-53; H0=float(H[0])
rows=lambda A:float(np.abs(A).sum(1).max()); RQ=rows(QI); LI=1+float(H.max())*(1+RQ); RB=rows(BE); R2=rows(D2)/H0**2
def lebesgue():
    """largest value of sum |l_j(x)|, l_j the Lagrange polynomials of the nodes; between the test points by Markov's inequality"""
    x=np.linspace(0,1,100001); t=0
    for j in range(NN):
        p=np.ones_like(x)
        for i in range(NN):
            if i!=j: p*=(x-gx_[i])/(gx_[j]-gx_[i])
        t=t+np.abs(p)
    return float(t.max())/(1-242*5e-6)
LEB=lebesgue(); PE={}; MAXE=[0.,0.,0.]
def ecum(M,e,S): return EB*M+LI*e+200*UR*S      # error of int_0^t f or int_t^1 f: M bound of f, e error of f at the nodes, S size of f
def products(ch):
    """products over the children, and bounds and errors of X, Y, Z, W=Y-Z, U=X-Z. One child: W=a, U=b, and all products without the child are exactly 1"""
    k=len(ch); r=O(); r.k=k; r.X,r.Xi=prods([c.p for c in ch]);r.Y,r.Yi=prods([c.y for c in ch]);r.Z,r.Zi=prods([c.z for c in ch])
    r.pX=math.prod(c.mp for c in ch);r.pY=math.prod(c.my for c in ch);r.pZ=math.prod(c.mz for c in ch); sa=1.01*sum(c.ea for c in ch);sb=1.01*sum(c.eb for c in ch); d=5*(k+1)*UR; r.eX=sa+d;r.eY=sb+d;r.eZ=sa+sb+d
    if k==1: c=ch[0]; r.mW,r.mU,r.mV,r.mT=c.ma,c.mb,0.,1.; r.eW,r.eU,r.eV=sa+d,sb+d,d; r.i=(0.,0.,0.,0.)
    else: r.mW,r.mU,r.mV,r.mT=r.pY+r.pZ,r.pX+r.pZ,1+r.pX+r.pY+r.pZ,r.pX+r.pY+r.pZ; r.eW=r.eU=sa+sb+2*d; r.eV=2*(sa+sb)+3*d; r.i=(r.eX,r.eY,r.eZ,r.eW)      # i: errors of the products without one child
    r.f=1.01*sum(c.fa+c.fb for c in ch)+2*d; return r
def note(eq,parts_,pen_,f0,m0):
    """total error that one multiset K can cause in a margin: value part (parts_) and penalties (pen_), each as (bound, error, size); f0: error of X-1, Y-1, W in the first cell"""
    t=eq
    for M,e,S in parts_: t+=ECM*(1+RAD)*M+LEB*ecum(M,e,S)+40*RB*UR*S
    for q,(M,e) in zip('XYW',pen_): t+=M*PE[q][0]+(LEB*e+40*RB*UR)*PE[q][1]
    r=H0/2/RAD; d2=m0*sum(k*(k-1)*r**(k-2) for k in range(12,30))*1.01/RAD**2+R2*(m0*r**12/(1-r)+f0+40*UR*H0)
    MAXE[0]=max(MAXE[0],t); MAXE[1]=max(MAXE[1],d2); MAXE[2]=max(MAXE[2],max(x[0] for x in parts_))
def state(tree,child):
    """a,b,I_A,I_B of a branch, q with f=L*size-q, and the error data"""
    ch=[child(c) for c in tree]; r=products(ch); s=O(); W=r.Y-r.Z; s.a=cum(r.X);s.b=cum(W); dA=r.X-r.Z;dB=W; q=cumend(1-r.X-r.Y+r.Z)
    mA,mB,mq=r.mU,r.mW,r.mV; gA,gB,gq=r.eU,r.eW,r.eV; wA=wB=1.; eq=0.;wq=1.; iX,iY,iZ,iW=r.i
    for c,x,y,z in zip(ch,r.Xi,r.Yi,r.Zi):
        dA=dA-x*c.IA+z*c.IB; dB=dB-(y-z)*c.IB; q+=c.q+cumend(c.IA*x+c.IB*(y-z)); u=r.pX/c.mp*c.mIA;v=r.pZ/c.mz*c.mIB;w=0. if r.k==1 else (r.pY/c.my+r.pZ/c.mz)*c.mIB; mA+=u+v;mB+=w;mq+=u+w
        wA+=c.wA+c.wB;wB+=c.wB;gA+=c.eA+c.wA*iX+c.eB+c.wB*iZ;w=0. if r.k==1 else c.eB+c.wB*iW;gB+=w;gq+=c.eA+c.wA*iX+w;eq+=c.eq;wq+=abs(c.q)
    gA+=(2*r.k+6)*UR*wA;gB+=(2*r.k+6)*UR*wB; s.IA=cumend(dA)-cum(dA);s.IB=cumend(dB)-cum(dB); s.p=1-s.a;s.y=1-s.b;s.z=1-s.a-s.b;s.q=q;s.n=size(tree)
    s.ma=(1+RAD)*r.pX;s.mb=(1+RAD)*r.mW;s.mp=1+RAD*r.pX;s.my=1+RAD*r.mW;s.mz=1+RAD*r.mT;s.mIA=(1+RAD)*mA;s.mIB=(1+RAD)*mB
    s.ea=ecum(r.pX,r.eX,1);s.eb=ecum(r.mW,r.eW,1);s.eA=ecum(mA,gA,2*wA);s.eB=ecum(mB,gB,2*wB);s.eq=eq+EB*mq+gq+200*UR*wA+(r.k+3)*UR*wq
    s.wA=float(np.abs(s.IA).max())+s.eA;s.wB=float(np.abs(s.IB).max())+s.eB; s.fa=H0*(EC[0]*r.pX+RQ*(r.f+20*UR));s.fb=H0*(EC[0]*r.mW+RQ*(r.f+20*UR)); return s
@lru_cache(None)
def st(tree): return state(tree,st)
@lru_cache(8000)
def kv(K):
    """val(K)=const + int_0^tau1 cx + int_0^tau2 cy + int_0^min cz for a multiset K of arms. v: cx, cy, cz, X, Y, W and, in the first cell, X-1, Y-1, W without cancellation"""
    ch=[st(c) for c in K]; p=products(ch); k=p.k; r=O(); r.n=sum(c.n for c in ch);r.q=1+sum(c.q for c in ch); cx=p.X;cy=p.Y;cz=-p.Z; m=[p.pX,p.pY,p.pZ];e=[p.eX,p.eY,p.eZ];w=[1.,1.,1.]; f=g=h=np.zeros(NN)
    for c,x,y,z in zip(ch,p.Xi,p.Yi,p.Zi):
        cx=cx-c.IA*x;cy=cy-c.IB*y;cz=cz+c.IB*z; m[0]+=p.pX/c.mp*c.mIA;m[1]+=p.pY/c.my*c.mIB;m[2]+=p.pZ/c.mz*c.mIB; e[0]+=c.eA+c.wA*p.eX;e[1]+=c.eB+c.wB*p.eY;e[2]+=c.eB+c.wB*p.eZ; w[0]+=c.wA;w[1]+=c.wB;w[2]+=c.wB
        a,b=c.a[0],c.b[0]; f=f+a-f*a;g=g+b-g*b;h=h+(a+b)-h*(a+b)      # 1-X, 1-Y, 1-Z
    r.v=(cx,cy,cz,p.X,p.Y,p.Y-p.Z,-f,-g,h-g); note(sum(c.eq for c in ch)+(k+2)*UR*abs(r.q),[(x,y+(2*k+4)*UR*z,z) for x,y,z in zip(m,e,w)],[(p.pX,p.eX),(p.pY,p.eY),(p.mW,p.eW)],2*sum(c.fa+c.fb for c in ch)+12*k*k*UR*1.01*H0,p.pX+p.pY+p.pZ); return r
def kv1(tree):
    """the same for K={tree}, not stored"""
    s=state(tree,st); r=O(); r.n=s.n;r.q=1+s.q; r.v=(s.p-s.IA,s.y-s.IB,-s.z+s.IB,s.p,s.y,s.y-s.z,-s.a[0],-s.b[0],s.a[0]); u=4*UR
    note(s.eq+2*UR*abs(r.q),[(s.mp+s.mIA,s.ea+s.eA+u*(1+s.wA),1+s.wA),(s.my+s.mIB,s.eb+s.eB+u*(1+s.wB),1+s.wB),(s.mz+s.mIB,s.ea+s.eb+s.eB+u*(1+s.wB),1+s.wB)],[(s.mp,s.ea+u),(s.my,s.eb+u),(s.ma,s.ea+u)],s.fa+s.fb,s.mp+s.my+s.ma); return r
# ------------------------------------------------------------------ penalty tables
def table(i,k,th):
    """tab[m,j] >= c_i(s)*A(tau,s), tau in cell m, s in cell j>=1; S0[m]: factor of kappa for the cell [0,SMIN]"""
    z0=np.arange(400)/400;wz=((np.arange(1,401)/400)**k-z0**k); tab=np.zeros((NC,NC))
    Fb=lambda s:float(wz@psi(th,np.maximum(s*(1-z0)/(1-s),1e-300)))
    for j in range(1,NC):
        a,b=ED[j],ED[j+1]; c=cfun(i,a)
        if b<1: cF=c*Fb(b)
        else:   # last cell: mean value of an upper bound of c(s)*Fbar(s) over the sub-cells of the constants, closed form on [TS[0],1); goes with x=H*sup|D|
            e=np.r_[a,TS[TS>a][::-1]]; l=math.log(1/(1-TS[0])); cF=(sum((w-u)*cfun(i,u)*max(th,Fb(w)) for u,w in zip(e[:-1],e[1:]))+(1-TS[0])*float(np.max(KAP[np.array(i)]))*max(1.,1+(math.log(1/th)-math.log(l))/l))/(b-a)
        v=np.where(ED[:-1]<b,th*np.minimum(1.,ED[1:]/a)**k,0.); tab[:,j]=np.where(ED[1:]>a,np.maximum(c*v,cF),c*v)
    S0=np.full(NC,Fb(SMIN)/(3-GAM)); S0[0]+=1/(k+GAM-3); return tab,S0*cfun(i,SMIN)*SMIN**3
TERMS=['X+','X-','Y+','Y-','W+','W-']
def tables(op):
    TB={}
    for sg in '+-':
        TB['X'+sg]=[table(IX['d'+sg,k],k,th) for k,th in op['X']];TB['Y'+sg]=[table(IX['c'+sg,k],k,th) for k,th in op['W']];TB['W'+sg]=[table(IX[q+sg,k],k,th) for q,k,th in op['Z']]
    both=lambda q,k:(IX[q+'+',k],IX[q+'-',k])      # '*': larger one of the two constants at every point, for differences D whose sign is not known
    TB['X*']=[table(both('d',k),k,th) for k,th in op['X']];TB['Y*']=[table(both('c',k),k,th) for k,th in op['W']];TB['W*']=[table(both(q,k),k,th) for q,k,th in op['Z']]
    return {k:(np.array([o[0] for o in v]),np.array([o[1] for o in v])) for k,v in TB.items()}
def set_errors(TBS):
    """PE: largest sum over the cells of (table)*(length)*(interpolation error for bound 1), and of (table)*(length); both signs added"""
    for q in 'XYW': PE[q]=[sum(max(float((M[:,1:]@(H[1:]*e)).max()) for TB in TBS for M in TB[q+sg][0]) for sg in '+-') for e in (EC[1:],1.)]
def parts(D,D0):
    """cell integrals of D+ and D- (upper bounds), and kappa with |D|<=kappa*s^2 in the first cell; D0: the values there, computed without cancellation"""
    I=(D*WQ).sum(1);u=hi(D);d=lo(D); xp=np.where(d>=0,np.maximum(I,0),np.where(u<=0,0,H*np.maximum(u,0))); xm=np.where(u<=0,np.maximum(-I,0),np.where(d>=0,0,H*np.maximum(-d,0))); xp[0]=xm[0]=0; xp[-1]=H[-1]*max(u[-1],0);xm[-1]=H[-1]*max(-d[-1],0); d2=(D2@D0)/H[0]**2
    return (xp,.5*max(d2.max(),0)+SL),(xm,.5*max(-d2.min(),0)+SL)
MT=np.minimum(AR[:,None],AR[None,:]); GE=np.maximum(AR-1,0)
def margin(d,c0,TB,Wt=None,quick=False):
    """lower bound over all (tau1,tau2) of c0+int_0^tau1 d0+int_0^tau2 d1+int_0^min d2 - penalties of (d3,d4,d5)"""
    cx,cy,cz,X,Y,Wd,X0,Y0,W0=d; g1,g2,g13,g23=[lo(cum(f)) for f in (cx,cy,cx+cz,cy+cz)]; lev=np.where(AR[:,None]<AR[None,:],g13[:,None]+g2[None,:],g1[:,None]+g23[None,:]); lev[AR,AR]=np.minimum(g13+g2,g1+g23); R=lev+c0
    for nm,D,D0 in (('X',X,X0),('Y',Y,Y0),('W',Wd,W0)):
        for t_,(x,k) in zip((nm+'+',nm+'-'),parts(D,D0)):
            if x.max()<=0 and k<=SL and Wt is None: R=R-SL*TB[t_][1][0].max(); continue
            M,S0=TB[t_]
            if Wt is None:
                if nm=='Y' and not quick:
                    B=(M*x)[:,:,::-1].cumsum(2)[:,:,::-1][:,:,GE]; B[:,:,0]+=S0*k; R=R-B[B.reshape(len(B),-1).max(1).argmin()].T
                else:
                    P=M@x+S0*k; P=P[P.max(1).argmin()]      # one option; for Y the condition tau1<=s is dropped
                    R=R-(P[:,None] if nm=='X' else P[None,:] if nm=='Y' else P[MT])
            else:
                w=Wt[t_]
                if nm!='Y': P=np.einsum('omj,oj->m',M,w*x)+(S0*w[:,:1]).sum(0)*k; R=R-(P[:,None] if nm=='X' else P[MT])
                else: B=np.einsum('omj,oj->mj',M,w*x); B=B[:,::-1].cumsum(1)[:,::-1][:,GE]; B[:,0]+=(S0*w[:,:1]).sum(0)*k; R=R-B.T
    return float(R.min()-EPS)
def rule_margin(K,rule,TB,Wt):
    v=kv(K); d=[x.copy() for x in v.v]; n=float(v.n);q=v.q
    for K2,p in rule:
        r=kv(K2)
        for x,y in zip(d,r.v): x-=p*y
        n-=p*r.n;q-=p*r.q
    return margin(d,L*n-q,TB,Wt)
def weights(w,TB):
    """integers/1024 on groups of cells -> weights per cell, columns sum to 1"""
    GR=np.array(CT['groups']); W={}
    for t_ in TERMS:
        a=np.array(w[t_])/1024; need(a.shape==(len(TB[t_][0]),GR.max()+1) and (a>=0).all() and (np.array(w[t_]).sum(0)==1024).all(),'weights %s %s %s %s'%(t_,a.shape,a.min(),set(np.array(w[t_]).sum(0)))); W[t_]=a[:,GR]
    return W
def rule_ok(K,ks,bal):
    """sum of weights, order of the replacements, mean number of arms"""
    s=(sum(map(leaves,K)),sum(map(size,K))); ok=sum(m for _,m in ks)==2**20 and all(m>0 for _,m in ks)
    if bal: ok&=sum(m*len(q) for q,m in ks)==len(K)*2**20
    else: ok&=all(len(q)==1 for q,_ in ks)
    for q,_ in ks:
        l=sum(map(leaves,q)); z=sum(map(size,q)); e=sum(map(nonE,q)); lim=0 if bal else 1
        ok&= len(q)>=1 and (l<s[0] or (l==s[0] and ((e<lim) or (e==lim and z<s[1]))))
    return ok
# ------------------------------------------------------------------ uniform estimates for many arms
pos=lambda x:np.maximum(x,0)
def up(f): return np.maximum(hi(f),0)*(1+1e-9)+1e-12
class U:
    """cell bounds for an arm type"""
    def __init__(s,c):
        z=st(c); s.leaf=not c; s.c=c; s.ah=up(z.a);s.al=pos(lo(z.a)-1e-12);s.bh=up(z.b);s.bl=pos(lo(z.b)-1e-12); s.Ap=up(z.IA);s.Am=up(-z.IA);s.Bp=up(z.IB);s.Bm=up(-z.IB); s.f=L*z.n-z.q; X1=float(z.p[0].min())
        W1=float(lo(z.b)[1]/ED[1]) if c else 1.   # lower bound of b/s at s=SMIN.. ; b(s)>=b(SMIN)(s/SMIN)^2
        s.b1=float((z.b[1].min())/ED[2]**2) if c else 0.; s.k=len(c)
def sx(r,N): x=np.maximum(1.,N*r); return x*np.exp(-x)
def step(rate):  # e[1:]: value at the right end of the cell
    """int_0^s rate(x)dx <= x-vector for the penalties: cell integrals of the cumulative upper bound"""
    e=np.r_[0,np.cumsum(H*rate)]; r=H*e[1:]; r[0]=0; return r
def pm(TB,nm,g,k): return min(float((M@g+S0*k).max()) for M,S0 in zip(*TB[nm]))
def pen(TB,dx,dy,dw,k):
    """an arm is deleted: D_X>=0 and D_W<=0; the sign of D_Y is not known"""
    return pm(TB,'X+',dx,k)+pm(TB,'Y*',dy,k)+pm(TB,'W-',dw,k)
def many(TB,low,dele,n,nu,split=False):
    """lower bound of value(S)-value(S minus one arm of type dele): S has at least nu leaves; at least n non-leaf arms, all of types low. dele=leaf: any number >=0 of non-leaf arms"""
    sh=ED[1:]; sl=ED[:-1]; leafcase=dele.leaf; X=(1-sl)**(nu-1 if leafcase else nu); N=n-1 if not leafcase else 0
    al=np.min([z.al for z in low],0) if low else np.ones(NC);be=np.min([z.bl for z in low],0) if low else np.ones(NC)
    X=X*(1-al)**N; Y=(1-be)**N
    # sums over the other non-leaf arms c: sum I_c * a_del * prod <= a_del*max(I_c/(a_c(1-a_c))) * sup x e^-x
    with np.errstate(divide='ignore',invalid='ignore'):
        rA=np.max([dele.ah*(z.Am+z.Bp)/(z.al*(1-z.ah)) for z in low],0) if low else np.zeros(NC); rB=np.max([dele.bh*z.Bm/(z.bl*(1-z.bh)) for z in low],0) if low else np.zeros(NC)
    if low:   # first cell, s<=0.002: a_del/a_c <= 1/X_c(SMIN), b_del(s) <= k_del s^2/2 and b_c(s) >= b1_c s^2 up to 1 percent; the factors 1.05 and 1.2 cover this and the factors 1/(1-a_c), 1/(1-b_c)
        rA[0]=max((z.Am[0]+z.Bp[0])*1.05 for z in low); rB[0]=max(z.Bm[0]*max(1,dele.k)/(2*z.b1)*1.2 for z in low) if not leafcase else 0.; rA[-1]=min(rA[-1],1e9);rB[-1]=min(rB[-1],1e9)
        # last cell(s): 1-a_c small is no problem because I_c vanishes at 1; plain bound I_c*n*prod is not needed
    t1=float(H@(dele.Ap*X+dele.Bp*Y)); t2=float(H@(dele.ah*X+dele.bh*Y)); t4=float(H@((1-sl)*dele.ah*X)); xl=(1-sl)**(nu-1) if leafcase else 1.
    t3=float(H@(rA*(sx(al,N) if N>0 else np.exp(-1.))*xl+rB*(sx(be,N) if N>0 else np.exp(-1.)))) if low else 0.
    gA=step(dele.ah*X);gB=step(np.maximum(dele.ah*X,dele.bh*Y)); t5=pen(TB,gA,gB,gA,.51); m=dele.f-t1-t2-t3-t4-t5-EPS
    return (m,(t1,t2,t3,t4,t5)) if split else m
# ------------------------------------------------------------------ the parts
def ts_(t): return '('+''.join(ts_(c) for c in t)+')'
def nm(t):
    j=0
    while len(t)==1: t=t[0];j+=1
    return 'p%d'%(j+1) if not t else ('%d'%j if j else '')+'['+' '.join(sorted(nm(c) for c in t))+']'
def part2(TBS):
    """pair rules for all pairs of arms outside the list 'open'; returns the open pairs"""
    R={}
    for a,b,ks,w,o in CT['pairs']: R[tuple(sorted((parse(a),parse(b))))]=([(tuple(sorted(parse(x) for x in q)),m) for q,m in ks],w,o)
    openp=[];low=9.
    for i,a in enumerate(ARMS):
        for b in ARMS[i:]:
            K=tuple(sorted((a,b)))
            if K not in R: openp.append(K); continue
            ks,w,o=R[K]; need(rule_ok(K,ks,True),'form of the rule '+nm(a)+' '+nm(b)); m=rule_margin(K,[(q,x/2**20) for q,x in ks],TBS[o],weights(w,TBS[o]) if w else None); low=min(low,m); need(m>=TGT,'pair %s %s %.6f'%(nm(a),nm(b),m))
    say('part 2:',len(R),'pair rules, smallest margin %.6f;'%low,'open pairs',len(openp)); return openp
def part3(TBS,openp):
    FS=set(openp); types=sorted({a for K in FS for a in K},key=lambda a:(leaves(a),size(a),a)); need(types[0]==(),'leaf'); NL=types[1:]; bad=lambda a,b:tuple(sorted((a,b))) in FS; selfb={a for a in types if bad(a,a)}
    long_={path(J),path(J+1)}|{thr(j,e) for e in EX for j in (J-1,J)}; need(not any(set(K)<=long_ for K in FS),'open pair of two long arms')
    UU={a:U(a) for a in types}; allNL=[UU[a] for a in NL]; TB=TBS[0]; nu0=CT['nu0']; m=many(TB,allNL,UU[()],0,nu0); need(m>=TGT,'leaf estimate %.5f'%m); say('part 3: at least',nu0,'leaves: margin >= %.5f'%m)
    sup=[]
    def rec(cur,s):
        if cur: sup.append(tuple(cur))
        for i in range(s,len(NL)):
            if all(bad(NL[i],c) for c in cur): rec(cur+[NL[i]],i+1)
    rec([],0); TH={}; low=9.
    for q in sup:
        lw=[UU[a] for a in q]; best=None
        for n in range(max(2,len(q)),40):
            m=max(many(TB,lw,UU[c],n,0) for c in q)
            if m>=TGT: best=n; low=min(low,m); break
        need(best is not None,'threshold'); TH[q]=best
    say('        ',len(sup),'support sets, thresholds',min(TH.values()),'to',max(TH.values()),', smallest margin %.5f'%low)
    fl=[x.split() for x in open(os.path.join(HERE,'thresholds.txt'))]; names={x[1]:parse(x[2]) for x in fl if x[0]=='type'}; need({tuple(sorted(names[i] for i in x[3:])):int(x[0]) for x in fl if x[0]!='type'}=={tuple(sorted(q)):n for q,n in TH.items()},'the table thresholds.txt')
    RS={}
    for s,ks,w,o in CT['roots']: RS[parse(s)]=([(tuple(sorted(parse(x) for x in q)),m) for q,m in ks],w,o)
    used=set(); nd_=0;nl=0;lowd=9.;lowl=9.;skip=0;cnt=0
    def multis():
        yield ()
        for q,n0 in TH.items():
            fr=[a for a in q if a in selfb]
            for n in range(len(q),n0):
                if n>len(q) and not fr: break
                for ex in itertools.combinations_with_replacement(fr,n-len(q)): yield tuple(sorted(q+ex))
    for q in multis():
        if any(not bad((),a) for a in set(q)): nus=range(0,1)   # leaf and some arm of q form a settled pair
        else: nus=range(0,nu0)
        cache={}
        def get(ms,nu):
            k=tuple(sorted(ms+((),)*nu))
            if k not in cache: cache[k]=kv1(k)
            return cache[k]
        for nu in nus:
            if len(q)+nu<2: continue
            S=tuple(sorted(q+((),)*nu))
            if S in EXS: continue
            cnt+=1
            if S in RS:
                ks,w,o=RS[S]; used.add(S); need(rule_ok((S,),ks,False),'form of the rule '+nm(S)); m=rule_margin((S,),[(x,y/2**20) for x,y in ks],TBS[o],weights(w,TBS[o]) if w else None); lowl=min(lowl,m); nl+=1; need(m>=TGT,'root %s %.6f'%(nm(S),m)); continue
            if SHORT and cnt%5: skip+=1; continue
            v=get(q,nu); best=-9.; op=([(q,nu-1)] if nu else [])+[(q[:i]+q[i+1:],nu) for i in range(len(q)) if i==0 or q[i]!=q[i-1]]
            for ms,n1 in op:
                w=get(ms,n1); best=max(best,margin([x-y for x,y in zip(v.v,w.v)],L*(v.n-w.n)-(v.q-w.q),TB,None,True))
                if best>=.0005: break
            lowd=min(lowd,best); nd_+=1; need(best>=TGT,'deletion %s %.6f'%(nm(S),best))
    say('        ',nl,'root rules with weights, smallest margin %.6f;'%lowl,nd_,'deletion rules, smallest accepted margin %.6f;'%lowd,'skipped (short):',skip); need(used==set(RS),'%d root rules in the certificate are not used'%(len(RS)-len(used))); return TH
def vabs(g): return np.maximum(np.maximum(hi(g),hi(-g)),0)      # bound of |g| on each cell
def long_error(TB,A,B,C,th):
    """bound of |f(T_C)-th f(T_A)-(1-th) f(T_B)| for the same tree with the arm A, B or C"""
    da,db,dA,dB=[getattr(C,k)-th*getattr(A,k)-(1-th)*getattr(B,k) for k in ('a','b','IA','IB')]; val=lambda s:L*s.n-s.q; ga,gb=vabs(da),vabs(db); t=abs(val(C)-th*val(A)-(1-th)*val(B))+float(H@(vabs(dA)+vabs(dB)+ga+gb))
    for nm,g,D0 in (('X*',ga,da[0]),('Y*',gb,db[0]),('W*',ga,da[0])): x=H*g; x[0]=0; t+=pm(TB,nm,x,.5*float(np.abs((D2@D0)/H[0]**2).max())+SL)
    return t
def tail(TB,first,m):
    """bound of the same error for arm number j>m against arm number m; first: the arm number 0. (Section 8)"""
    a,b=first.a,first.b; t=T; lim=(1-np.exp(-t),t-1+np.exp(-t),math.exp(-1)*(1-np.exp(t-1)),1-t+math.exp(-1)-np.exp(-t)); A0,B0,G0,H0=[1.01*float(vabs(x-y).max()) for x,y in zip((a,b,first.IA,first.IB),lim)]; need(A0<=1.02,'start of the tail'); fac=math.factorial; c=G0+B0+H0
    ab=1.02/fac(m); s=4*sum((2**(i+1)+c)/fac(i+1) for i in range(m,m+40))+2*2*ab+2*1.02/fac(m)      # f and I_A; a,b; I_B
    g=H*2*ab*np.minimum(1,ED[1:])**m; g[0]=0; return s+sum(pm(TB,q,g,2*ab*SMIN**(m-2)) for q in ('X*','Y*','W*'))
def part4(TBS):
    """long threads: arm j>J as convex combination of j=J-1,J; seven values of j, then the limit"""
    TB=TBS[0]; worst=0.; tl=0.
    for e in [None]+EX:
        f=(lambda j:st(path(j+1))) if e is None else (lambda j:st(thr(j,e))); A,B=f(J-1),f(J)
        for j in range(J+1,J+8): worst=max(worst,min(long_error(TB,A,B,f(j),th) for th in np.linspace(0,.3,61)))
        tl=max(tl,tail(TB,f(0),J+7))
    say('part 4: long threads: largest error %.3e for the next seven lengths, at most %.1e more for all others; twice the sum with the reserve: %.3e'%(worst,tl,2*(worst+tl+EPS))); need(2*(worst+tl+EPS)<TGT,'long threads')
def part5():
    """trees path + exceptional tree, and paths"""
    v0=6*L-13/24; r=[]
    for e in EX:
        for j in range(1,J+2):
            s=state(nd(path(j-1),e) if j>1 else (e,),st)     # rooted at the path vertex next to e
            r.append((L*s.n-s.q-v0,j,nm(e),round(s.n)))
    r.sort(); say('part 5: path+exceptional tree: smallest f-v0:',[('%.6f'%x[0],x[1],x[2]) for x in r[:5]]); eq=[x for x in r if abs(x[0])<1e-9]; need(len(eq)==2 and all(x[3]==6 for x in eq) and r[len(eq)][0]>2*TGT,'base trees')
    pv=[]
    for n in range(2,16): s=state((path(n-1),),st); pv.append(L*n-s.q-v0)
    say('        paths: f-v0 is %.6f for n=2 and at least %.6f for n=3..15'%(pv[0],min(pv[1:]))); need(pv[0]>3e-4 and min(pv[1:])>.02,'paths')
def closed(): 
    for e in EX:
        need(len(e)>=2,'exceptional root'); 
        def sub(t):
            for c in t: need(len(c)<2 or c in EXS,'E not closed'); sub(c)
        sub(e)
# ------------------------------------------------------------------ Part 0: self-test. A second, plain evaluation (trapezoid rule on another grid, no cells, no bounds)
NR=3000; RT=(np.arange(NR+1)/NR)**3; RD=np.diff(RT)
def rc(f): return np.r_[0,np.cumsum((f[1:]+f[:-1])/2*RD)]
def ri(f): return float(rc(f)[-1])
@lru_cache(None)
def rs(tree):
    ch=[rs(c) for c in tree]; s=O(); P=lambda g,i=None:np.prod([np.ones(NR+1)]+[g(c) for j,c in enumerate(ch) if j!=i],0); x,y,z=lambda c:1-c.a,lambda c:1-c.b,lambda c:1-c.a-c.b
    X,Y,Z=P(x),P(y),P(z); s.a,s.b=rc(X),rc(Y-Z); u,w,q=X-Z,Y-Z,1-X-Y+Z; s.q=0
    for i,c in enumerate(ch): xi,yi,zi=P(x,i),P(y,i),P(z,i); u=u-xi*c.IA+zi*c.IB; w=w-(yi-zi)*c.IB; q=q+c.IA*xi+c.IB*(yi-zi); s.q+=c.q
    s.q+=ri(q); s.IA=ri(u)-rc(u);s.IB=ri(w)-rc(w); s.f=L*size(tree)-s.q; return s
def rrule(K,rule):
    """constant and functions of tau1, tau2, min, then D_X, D_Y, D_W"""
    def one(K):
        ch=[rs(c) for c in K]; P=lambda g,i=None:np.prod([np.ones(NR+1)]+[g(c) for j,c in enumerate(ch) if j!=i],0); x,y,z=lambda c:1-c.a,lambda c:1-c.b,lambda c:1-c.a-c.b; X,Y,Z=P(x),P(y),P(z); k=range(len(ch))
        return [sum(c.f for c in ch)-1,rc(X-sum(ch[i].IA*P(x,i) for i in k)),rc(Y-sum(ch[i].IB*P(y,i) for i in k)),rc(-Z+sum(ch[i].IB*P(z,i) for i in k)),X,Y,Y-Z]
    d=one(K)
    for K2,p in rule: d=[x-p*y for x,y in zip(d,one(K2))]
    return d
def rcon(i):
    if isinstance(i,tuple): return np.max([rcon(j) for j in i],0)
    s=np.maximum(RT,1e-12); lt=np.log(TS[::-1]); return np.where(s>=TS[0],KAP[i]*(1-s),np.where(s<=TS[-1],CV[-1,i]*(TS[-1]/s)**GAM,np.exp(np.interp(np.log(s),lt,np.log(CV[::-1,i])))))
RP=np.unique(np.r_[0,1,np.arange(60,NR+1,140),NR]); RW=np.r_[0,RD]/2+np.r_[RD,0]/2; gz,wz_=np.polynomial.legendre.leggauss(80); gz=(gz+1)/2;wz_=wz_/2
def rA(k,th):
    """A(tau,s): rows tau (points RP), columns s"""
    s=RT[1:-1,None]; g=lambda e:np.log1p(e)/e; e=s*(1-gz**(1/k))/(1-s); y=th*g(e); F=np.r_[0,np.where(y<1,(-np.log(np.minimum(y,1))-1)/g(e)+th,0)@wz_,0]; t=RT[RP][:,None]
    return np.where(t<=RT[None,:],th*np.minimum(1,t/np.maximum(RT[None,:],1e-300))**k,F[None,:])
def rtables(op):
    R={}
    for nm,key,l in (('X','X',[('d',k,th) for k,th in op['X']]),('Y','W',[('c',k,th) for k,th in op['W']]),('W','Z',op['Z'])):
        for sg in '+-*': R[nm+sg]=np.array([rA(k,th)*rcon((IX[q+'+',k],IX[q+'-',k]) if sg=='*' else IX[q+sg,k])*RW for q,k,th in l])
    return R
def rpen(R,t_,D): return float((R[t_]@D).max(1).min())
def rmargin(K,rule,R,Wt):
    """left side of (2) at the points (tau1,tau2) in RP x RP; the best option for each term if there are no weights"""
    c,f,g,h,DX,DY,DW=rrule(K,rule); n=len(RP); mn=np.minimum(np.arange(n)[:,None],np.arange(n)[None,:]); V=c+f[RP][:,None]+g[RP][None,:]+h[RP][mn]; cell=np.clip(np.searchsorted(ED,RT,side='right')-1,0,NC-1); ge=RT[RP][:,None]<=RT[None,:]
    for nm,D in (('X',DX),('Y',DY),('W',DW)):
        for sg,d in (('+',np.maximum(D,0)),('-',np.maximum(-D,0))):
            M=R[nm+sg]*d; M=(M*Wt[nm+sg][:,cell][:,None,:]).sum(0)[None] if Wt else M
            if nm=='Y': V=V-np.einsum('oms,ts->otm',M,ge).min(0)
            else: P=M.sum(2).min(0); V=V-(P[:,None] if nm=='X' else P[mn])
    return float(V.min())
def brute(tree):
    """number of (order, vertex) with colour 3 or more over all orders"""
    ad=[]
    def add(t,p):
        i=len(ad); ad.append([p] if p>=0 else [])
        if p>=0: ad[p].append(i)
        for c in t: add(c,i)
    add(tree,-1); n=0
    for o in itertools.permutations(range(len(ad))):
        col={}
        for v in o:
            u={col[w] for w in ad[v] if w in col}; c=1
            while c in u: c+=1
            col[v]=c; n+=c>2
    return n
def changes(arms,c,rest):
    """whole tree: u with the branches 'rest' and one branch w that carries the arms; arm c is deleted. The value lost at c, at w, at the other arms, at u and in the rest, and f(T)-f(T')"""
    S=[rs(x) for x in arms]; C_=rs(c); Rr=[rs(x) for x in rest]; one=np.ones(NR+1); up_=rs(nd(*rest)); A=S+[up_]; P=lambda l,g,i=None:np.prod([one]+[g(x) for j,x in enumerate(l) if j!=i],0); x,y,z=lambda e:1-e.a,lambda e:1-e.b,lambda e:1-e.a-e.b; ac,bc=C_.a,C_.b; X,Y,Z=P(A,x),P(A,y),P(A,z)
    lc=ri(C_.IA*X+C_.IB*(Y-Z)); lw=ri(ac*X+bc*Y-(ac+bc)*Z); lo_=-sum(ri(e.IA*ac*P(A,x,i)+e.IB*(bc*P(A,y,i)-(ac+bc)*P(A,z,i))) for i,e in enumerate(S))
    n,o=rs(nd(*arms,c)),rs(nd(*arms)); V=lambda e:1-P(Rr+[e],x)-P(Rr+[e],y)+P(Rr+[e],z); lu=ri(V(n)-V(o)); k=range(len(Rr)); rate=lambda e,i:Rr[i].IA*x(e)*P(Rr,x,i)+Rr[i].IB*(y(e)*P(Rr,y,i)-z(e)*P(Rr,z,i)); lr=sum(ri(rate(n,i)-rate(o,i)) for i in k)
    return (lc,lw,lo_,lu,lr),rs(nd(nd(*arms,c),*rest)).f-rs(nd(nd(*arms),*rest)).f,C_.f
def part0(TBS):
    """every bound used below must be at least as large as the plain value; this part fails if a bound is made too small"""
    import random
    rng=random.Random(1); tol=2e-5; R=[rtables(o) for o in CT['options']]; p=path; sp=nd(p(1),p(2),p(2)); need(brute(sp)*24==13*720,'Q=13/24 for the spider 1,2,2, all 720 orders')
    for t in (p(6),nd(p(1),p(1),p(2),p(1)),nd(nd(p(1),p(1)),p(2),p(1))): need(abs(brute(t)/math.factorial(size(t))-rs(t).q)<1e-6 and abs(rs(t).q-st(t).q)<1e-6,'self-test: Q by all orders')
    low=9.
    for _ in range(300):       # Psi, and the penalty tables entry by entry
        k,pw=rng.choice(KC),rng.choice([0,1,2,3]); v=10**rng.uniform(-2,1); t=rng.uniform(.01,.98); u=gz**(1/k); e=t*(1-u)/(1-t); g=np.log1p(e)/e; y=v*u**pw*g; q=float(np.where(y<1,(-np.log(np.minimum(y,1))-1)/g+v*u**pw,0)@wz_); b=Psi_up(k,pw,v,t); need(b>=q-1e-3*(q+1e-3),'self-test: Psi %.6f %.6f'%(b,q))
    for TB,Rt in zip(TBS,R):
        for t_ in TB:
            for o in range(len(TB[t_][0])):
                for _ in range(12):
                    m=rng.randrange(1,len(RP)); a,b=sorted((rng.randrange(1,NC),rng.randrange(1,NC+1))); b=max(b,a+1); i=(RT>=ED[a])&(RT<=ED[b]); q=float((Rt[t_][o][m]*i).sum()); c=min(int(np.searchsorted(ED,RT[RP[m]],side='right'))-1,NC-1); e=float(TB[t_][0][o][c,a:b]@H[a:b]); w=float((Rt[t_][o][m][i]).max()); need(e>=q*(1-2e-3)-2*w-1e-9,'self-test: table %s %.5f %.5f'%(t_,e,q))
                q=float((Rt[t_][o][-1]*(RT<=SMIN)*RT**2).sum()); need(TB[t_][1][o][-1]>=q*.98,'self-test: table, first cell')
    for _ in range(40):        # a difference D_Y that changes its sign: the larger weight at every point, not the larger sum
        x=H*np.array([rng.random()**6 for _ in range(NC)]); x[0]=0; z=0*x; q=min(float((np.maximum(M,N)@x+.5*np.maximum(S,U_)).max()) for M,N,S,U_ in zip(TBS[0]['Y+'][0],TBS[0]['Y-'][0],TBS[0]['Y+'][1],TBS[0]['Y-'][1])); need(pen(TBS[0],z,x,z,.5)>=q+pen(TBS[0],z,z,z,.5)-pm(TBS[0],'Y*',z,.5)-1e-9,'self-test: sign of D_Y')
    sample=[(tuple(parse(x) for x in r[:2]),r[2],r[3],r[4]) for r in rng.sample(CT['pairs'],25)]+[((parse(r[0]),),r[1],r[2],r[3]) for r in rng.sample(CT['roots'],25)]; gap=[]
    for K,ks,w,o in sample:
        rule=[(tuple(parse(x) for x in q),m/2**20) for q,m in ks]; Wt=weights(w,TBS[o]) if w else None; gap.append(rmargin(K,rule,R[o],Wt)-rule_margin(tuple(sorted(K)),[(tuple(sorted(q)),m) for q,m in rule],TBS[o],Wt))
    c=[p(1),p(2),nd(p(1),p(2)),nd(p(1),p(2),p(2))]
    for ar in ([c[2]]*6,[c[3]]*5+[p(1)]*3,[p(2)]*7+[p(1)],[c[2],c[3],p(1),p(1)],[p(1)]*8+[p(2)]*3):
        S=nd(*ar); S1=nd(*ar[1:]); x,y=kv1(S),kv1(S1); gap.append(rmargin((S,),[((S1,),1.)],R[0],None)-margin([a-b for a,b in zip(x.v,y.v)],L*(x.n-y.n)-(x.q-y.q),TBS[0],None,True))
    need(min(gap)>=EPS-tol/2,'self-test: margins %.6f'%min(gap)); need(max(gap)<.1,'self-test: margins far too small')
    # uniform estimates, term by term: whole tree <= integral bound <= program
    for ar,c_ in (([c[2]]*9,c[2]),([c[3]]*8,c[3]),([c[2]]*4+[c[3]]*4,c[2]),([p(2)]*12,p(2)),([p(1)]*11,p(1)),([p(1)]*11+[c[2]],p(1)),([p(1)]*11+[p(2)]*2,p(1))):
        S1=ar[:]; S1.remove(c_); non=[a for a in S1 if a]; leaf=not c_; T_=sorted(set(a for a in ar if a)); m,b=many(TBS[0],[U(a) for a in T_],U(c_),0 if leaf else len(non)+1,ar.count(()),True)
        Q=[rs(a) for a in S1]; C_=rs(c_); P=lambda g,i=None:np.prod([np.ones(NR+1)]+[g(q) for j,q in enumerate(Q) if j!=i],0); x,y=lambda q:1-q.a,lambda q:1-q.b; X,Y=P(x),P(y); pp=lambda f:np.maximum(f,0); ga=rc(C_.a*X);gb=rc(np.maximum(C_.a*X,C_.b*Y))
        ex=[ri(pp(C_.IA)*X+pp(C_.IB)*Y),ri(C_.a*X+C_.b*Y),ri(sum(C_.a*(pp(-q.IA)+pp(q.IB))*P(x,i)+C_.b*pp(-q.IB)*P(y,i) for i,q in enumerate(Q))),ri((1-RT)*C_.a*X),rpen(R[0],'X+',ga)+rpen(R[0],'Y*',gb)+rpen(R[0],'W-',ga)]
        need(all(u>=v-tol/10 for u,v in zip(b,ex)),'self-test: uniform estimate %s %s'%(b,ex)); need(m<=C_.f-sum(ex) and abs(m+sum(b)-C_.f)<=1.1*EPS,'self-test: uniform estimate, a term is missing')
        for rest in ([p(1)],[p(2),c[2]],[p(1),p(2),p(3)]):
            l,df,fc=changes(S1,c_,rest); need(abs(df-(fc-sum(l)))<tol,'self-test: list of changes'); need(all(u<=v+tol/10 for u,v in zip(l,ex)),'self-test: a change is larger than its bound %s %s'%(l,ex))
    for e in (None,EX[1]):
        f=(lambda j:path(j+1)) if e is None else (lambda j:thr(j,e))
        for j,th in ((J+1,.2),(J+4,.15),(J+7,0.)):
            A,B,C_=f(J-1),f(J),f(j); d={k:np.abs(getattr(rs(C_),k)-th*getattr(rs(A),k)-(1-th)*getattr(rs(B),k)) for k in ('a','b','IA','IB')}; q=abs(rs(C_).f-th*rs(A).f-(1-th)*rs(B).f)+ri(sum(d.values()))+rpen(R[0],'X*',d['a'])+rpen(R[0],'Y*',d['b'])+rpen(R[0],'W*',d['a']); need(long_error(TBS[0],st(A),st(B),st(C_),th)>=q-1e-7,'self-test: long threads')
        A,B=rs(f(J+7)),rs(f(J+9)); need(tail(TBS[0],st(f(0)),J+7)>=abs(A.f-B.f)+ri(sum(np.abs(getattr(A,k)-getattr(B,k)) for k in ('a','b','IA','IB')))-1e-12,'self-test: tail')
    say('part 0: self-test: no bound is smaller than the plain value; plain margin minus margin of the program: %.6f to %.6f'%(min(gap),max(gap)))
if __name__=='__main__':
    closed(); TBS=[tables(o) for o in CT['options']]; set_errors(TBS); part0(TBS); part1(); op=part2(TBS); TH=part3(TBS,op); part4(TBS); part5()
    bud=2*MAXE[0]+1e-9; say('errors: largest bound of a function at distance %.2f: %.3g; total error of a margin <= %.1e (reserve %.1e); of kappa in the first cell <= %.1e (reserve %.1e)'%(RAD,MAXE[2],bud,EPS,MAXE[1],SL)); need(bud<EPS,'error budget'); need(MAXE[1]<SL,'error budget, first cell')
    say('ALL PARTS OK' if not FAIL else 'NOT OK: %d failures'%len(FAIL)); sys.exit(bool(FAIL))
