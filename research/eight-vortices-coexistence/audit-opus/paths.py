"""Independent rigorous path verification (referee).  usage: paths.py {A-,A+,S-,S+}
A parametrised by the height difference sigma of its two singletons (mu unknown); S by mu.
On each adaptive cell: Krawczyk existence/uniqueness, chain to previous cell, inertia of Hessian on the dZ slice,
and for A the sign of dmu/dsigma. Union of cells = stated closed interval."""
from rigorous import *
from fractions import Fraction as Fr
part=sys.argv[1]
lo,hi,h0,want,branch={'A-':('0.02','0.2914',Fr(1,1000),1,'A'),'A+':('0.2922','0.42',Fr(1,1000),0,'A'),
 'S-':('3.04','3.1250',Fr(1,1000),0,'S'),'S+':('3.1254','3.15',Fr(1,2000),1,'S')}[part]
m=Q.minima(3.12,40); s=[]
for e,v in m:
    if all(abs(e-f)>1e-7 for f,_ in s): s.append((e,v))
e,v=s[0 if branch=='A' else 1]; X=Q.newton(Q.seed(v,3.12),mp.mpf('3.12'),v.tolist()); z=Q.config(X)[:,2]
fa=lambda q:arb(q.numerator)/arb(q.denominator)
if branch=='A':
    i1,i2=sorted([i for i in range(N) if min(abs(z[i]-z[j]) for j in range(N) if j!=i)>1e-4],key=lambda i:z[i])
    X=rotate_to_mirror(X,i1); x=approx(X)+[arb('3.12')]; cur=Fr(int(round((z[i2]-z[i1])*10**6)),10**6)
else:
    X=rotate_to_mirror(X,int(np.argmax(z))); x=approx(X); cur=Fr(312,100)
    c=Q.config(X); PM=[int(np.argmin(np.linalg.norm(c-q*[-1,-1,1],axis=1))) for q in c]
def symS(x):
    if branch=='A': return x
    y=list(x)
    for i in range(N):
        for k in range(3): y[3*i+k]=(x[3*i+k]+(1 if k==2 else -1)*x[3*PM[i]+k])/2
        y[24+i]=(x[24+i]+x[24+PM[i]])/2
    y[33]=arb(0); return y
x=symS(x); ref=[[x[3*i+k].mid() for k in range(3)] for i in range(N)]
fun=(lambda X,p:bordered(X,p,ref,i1,i2)) if branch=='A' else (lambda X,p:sysarb(X,p,ref))
def solve(x,p):
    x=[t.mid() for t in x]
    for _ in range(12):
        F,J=fun(x,fa(p)); d=(mid(mid(arb_mat([[t.mid() for t in r] for r in J])).inv())*col([t.mid() for t in F])).entries()
        x=symS([(a-b).mid() for a,b in zip(x,d)])
        if max(abs(float(t)) for t in d)<1e-40: break
    else: raise RuntimeError('newton')
    n=len(x); _,J=fun(x,fa(p)); ev=[arb(0)]*n; ev[34 if n==35 else 32]=arb(1)
    T=(mid(arb_mat([[t.mid() for t in r] for r in J])).inv()*col(ev)).entries(); return [t.mid() for t in x],[t.mid() for t in T]
lo,hi=Fr(lo),Fr(hi); 
while cur!=lo:   # walk (non-rigorous) to the start
    cur=max(lo,cur-Fr(1,200)) if cur>lo else min(lo,cur+Fr(1,200)); x,_=solve(x,cur)
p=lo; h=h0; n=0; prev=None; mus=None; minh=h
while p<hi:
    h=min(h,(hi-p)/2); q=p+h; x1,T=solve(x,q); out=cell(fun,x1,(T,fa(q)),fa(h),None); ok=False
    if out:
        box,rad,slope,r=out; 
        ok=inertia(box[:34],False)==want
        if ok and branch=='A': ok=bool(slope[34]>0) if part=='A+' else bool(slope[34]<0)
        if ok and n%200==0: assert inertia(box[:34],True)==want
    if not ok: h=h/2; assert h>Fr(1,10**9),('stuck',float(p)); continue
    start=[c0-t0*fa(h)+ball(rad) for c0,t0 in zip(x1,T)]
    if prev is not None:   # both end enclosures lie in one ball carrying a unique root at the shared parameter
        xj=[t.mid() for t in start]; dist=max([abs(a-c).upper() for y in (prev,start) for a,c in zip(y,xj)],key=float)
        for mult in (2,8,1.05):
            if cell(fun,xj,([arb(0)]*len(xj),fa(p)),0,(dist*mult).upper()): break
        else: raise AssertionError('join')
    prev=[c0+t0*fa(h)+ball(rad) for c0,t0 in zip(x1,T)]
    if n==0: first=start
    minh=min(minh,h); n+=1; p+=2*h; x=x1; h=min(h0,h*Fr(5,4)); h=Fr(int(h*10**9),10**9)
k=34 if branch=='A' else 32
print(part,'OK: cells',n,'min half width',float(minh),'param',float(lo),'to',float(hi),'negative index',want,
 '| ',('mu' if branch=='A' else 'w'),'from',first[k].str(14),'to',prev[k].str(14))
