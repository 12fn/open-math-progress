# Tests every inequality of shoes-every-n.md against values computed from the definition (absorbing chain on pairs of colour sets).
# usage: check_def.py path/to/driver [seed]
import sys,itertools,math,subprocess,numpy as np
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
if len(sys.argv) not in (2,3): sys.exit("usage: check_def.py path/to/driver [seed]")
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 1)
drv=subprocess.Popen([sys.argv[1]],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def ask(*a): drv.stdin.write(" ".join(repr(float(z)) if isinstance(z,(float,np.floating)) else str(z) for z in a)+"\n"); drv.stdin.flush(); return float(drv.stdout.readline())
CH={}
def chain(N):
    if N not in CH:
        st=[s for s in itertools.product((0,1,2),repeat=N)]; ix={s:i for i,s in enumerate(st)}; nxt=np.zeros((2,len(st),N),int)
        for side in(0,1):
            for s in st:
                for c in range(N):
                    if s[c]==2-side: nxt[side,ix[s],c]=-1-c     # colour c is already on the other side: match
                    else: t=list(s); t[c]=1+side; nxt[side,ix[s],c]=ix[tuple(t)]
        order=sorted(range(len(st)),key=lambda i:-sum(z>0 for z in st[i])); CH[N]=(st,ix,nxt,order)
    return CH[N]
def Yall(p):
    """P(first left-right match has colour i), draws left,right,left,...  exact linear recursion over the pairs of sets"""
    N=len(p); st,ix,nxt,order=chain(N); V=np.zeros((2,len(st),N))   # V[side][state] = law of Y when `side` draws next
    for i in order:
        r=np.zeros((2,N)); stay=np.zeros(2)
        for side in(0,1):
            for c in range(N):
                j=nxt[side,i,c]
                if j<0: r[side,-1-j]+=p[c]
                elif j==i: stay[side]+=p[c]
                else: r[side]+=p[c]*V[1-side][j]
        d=1-stay[0]*stay[1]
        if d<=1e-300: continue
        V[0][i]=(r[0]+stay[0]*r[1])/d; V[1][i]=(r[1]+stay[1]*r[0])/d
    return V[0][ix[(0,)*N]]
def D(p): p=np.array(p); y=Yall(p); x=p*p/(p*p).sum(); return np.maximum(x-y,0).sum(),x,y
bad=0
def chk(name,ok,info=""):
    global bad
    if not ok: bad+=1; print("VIOLATION",name,info)
cnt={}
def tick(n): cnt[n]=cnt.get(n,0)+1
# simulation sanity check of the chain
p=np.array([.45,.25,.2,.1]); y=Yall(p); R=np.random.default_rng(5); c=np.zeros(4)
for _ in range(20000):
    L=set();Rr=set();s=0
    while True:
        k=R.choice(4,p=p)
        if k in (Rr if s==0 else L): c[k]+=1; break
        (L if s==0 else Rr).add(k); s^=1
print("chain",y,"simulation",c/20000); assert abs(y-c/20000).max()<.02
for it in range(60):
    n=int(rng.integers(2,6)); x=float(rng.uniform(.05,.8)); o=rng.dirichlet(np.ones(n)*rng.choice([.5,2,20]))*(1-x); p=np.r_[x,o]; q=1-x; y=Yall(p); B=(o*o).sum()
    # Y_0 = x sum_k sum_words g_k(w)
    S=0; 
    for r in range(n+1):
        for sub in itertools.combinations(range(n),r):
            w=o[list(sub)].sum(); # mass of words of length k with colour set exactly sub
            for r2 in range(r+1):
                for s2 in itertools.combinations(sub,r2):
                    m=o[list(s2)].sum(); sg=(-1)**(r-r2); f=lambda z: 1/(1-z*m)   # sum_k m^k z^k
                    S+=sg*((2-w)*f(1-w)-(1+q-w)*f(q-w))
    chk("Y0 formula",abs(x*S-y[0])<1e-9,(x*S,y[0])); tick("Y0 formula")
    chk("Jensen",ask("YL",x,B/q**2)<=y[0]+1e-12); tick("Jensen")
    # merging and lower bound for two special colours
    i=int(rng.integers(1,n+1)); a=p[i]; Bi=(p*p).sum()-x*x-a*a
    chk("Yone",ask("Y1",float(a),x,float(Bi))<=y[i]+1e-12,(p,i)); tick("Yone"); chk("Yone div",ask("Yd",float(a),x,float(Bi))*a*a<=y[i]+1e-12); tick("Yone div")
    if n>=3:
        h=math.hypot(p[1],p[2]); Bs=(p[3:]**2).sum(); 
        if Bs>0:
            lo=ask("Y1",x,h,float(Bs))+ask("Y1",h,x,float(Bs)); chk("merged pair",lo<=y[:3].sum()+1e-12,(p,)); tick("merged pair")
            f=rng.uniform(.5,1,2); lo=ask("Y1",x*f[0],h*f[1],float(Bs))+ask("Y1",h*f[1],x*f[0],float(Bs)); chk("Blanking",lo<=y[:3].sum()+1e-12); tick("Blanking")
    j=int(np.argmax(p)); r=ask("rho",float(p[j]),float((p*p).sum()))
    for i in range(n+1):
        if i!=j and 0<p[i]<=r: chk("rho",p[i]**2/(p*p).sum()<y[i]); tick("rho")
# pair convexity: second derivative in w=uv by central differences with Richardson
def Y0w(x,sg,w,rest): r=math.sqrt(max(sg*sg/4-w,0)); return Yall(np.r_[x,sg/2+r,sg/2-r,rest])[0]
mx=0
for it in range(60):
    n=int(rng.integers(2,6)); c=rng.uniform(.8,2.3); x=float(c/(c+math.sqrt(n))); q=1-x; o=rng.dirichlet(np.ones(n)*rng.choice([5,40,200])) 
    sg=q*(o[0]+o[1]); rest=q*o[2:]; w=q*q*o[0]*o[1]; m=min(w,sg*sg/4-w)
    if m<1e-7: continue
    h=min(m*.45,.002); d=lambda h:(Y0w(x,sg,w+h,rest)-2*Y0w(x,sg,w,rest)+Y0w(x,sg,w-h,rest))/h**2; Yww=(4*d(h/2)-d(h))/3
    s2=x*x+q*q*(o*o).sum(); th=float(n*(o*o).sum())*(1+1e-12); bound=ask("C",n,x,float(o[0]+o[1]-2/n),th); act=Yww*s2**3/(8*x*x); err=1e-15/h**2*30
    mx=max(mx,act/bound); chk("Y_ww bound",act<=bound+err+1e-6,(n,x,o,act,bound)); tick("Y_ww bound")
print("largest (true Y_ww)/(bound):",mx)
# scale derivative Z: put mass t on a new colour
for m in range(2,7):
    for c in (.9,1.3,1.56,2.):
        x=c/(c+math.sqrt(m)); base=np.r_[x,np.full(m,(1-x)/m)]; f=lambda t: Yall(np.r_[base*(1-t),t])[0]; t=1e-5; der=(-3*f(0)+4*f(t)-f(2*t))/(2*t); Z=ask("Z",m,x)
        chk("Z",abs(-der-Z)<1e-6,(m,c,-der,Z)); tick("Z")
        chk("Dunif",abs(D(base)[1][0]-D(base)[2][0]-ask("DU",m,x))<1e-9); tick("Dunif")
print("checks done:",cnt); assert min(cnt.values())>=20 and len(cnt)==10
print("ALL OK" if not bad else f"{bad} VIOLATIONS"); sys.exit(1 if bad else 0)
