"""Shi/PROOF versus Feldbrugge-Pen-Turok: rational lens 1/(1+z^2), kappa=-1,-1/4,+1 (alpha=-2kappa).
A: ascent arms of every nonreal saddle, both half planes. B: bisected change points.
C: contour-free check: E=int_R exp(i phi)dx by quadrature vs sums of thimble integrals (nu=1)."""
from named_lenses import *
from itertools import product,combinations
NP=24
BS=[1,2,3,5,10,30,100]
def adv(L,b,S,z,v,t0,t1): # g(z)=v-i tau, tau from t0 to t1 (descent)
    t=t0
    while t<t1:
        d=L.g1(z,b); hz=mpf('0.2')/(sum(1/abs(z-x) for x in S)+sum(2/abs(z-p) for p,_ in L.P))
        t2=min(t1,t+hz*abs(d)); w=v-1j*t2; y=z-1j*(t2-t)/d
        for _ in range(60):
            e=(L.g(y,b)-w)/L.g1(y,b); y-=e
            if abs(e)<mpf(10)**-38: break
        z=y;t=t2
    return z
def J(L,b,S,s):
    from numpy.polynomial.legendre import leggauss
    X=[(mp.mpf(0),0)]; v=L.g(s,b); G2=L.g2(s,b); oth=sum(1/abs(s-x) for x in S if x!=s)+sum(2/abs(s-p) for p,_ in L.P)
    arms=[];ends=[]
    dr=sqrt(-2j/G2); sm=sqrt(mpf(45)/b); np_=NP; nodes,wts=leggauss(16)
    for sg in (1,-1):
        tot=mpc(0); sig0=mpf('1e-3')/oth/abs(dr); z=s+sg*dr*sig0
        for _ in range(60):
            e=(L.g(z,b)-(v-1j*sig0**2))/L.g1(z,b); z-=e
            if abs(e)<mpf(10)**-38: break
        t=sig0**2; first=(z,t)
        for k in range(np_):
            for x,wt in zip(nodes,wts):
                q=sm*(k+(1+mpf(float(x)))/2)/np_; 
                if q<sig0: zz=s+sg*dr*q; dz=sg*dr
                else: z=adv(L,b,S,z,v,t,q*q); t=q*q; dz=-1j*2*q/L.g1(z,b)
                tot+=dz*mp.exp(-b*q*q)*mpf(float(wt))*sm/np_/2
        arms.append(tot); 
        z=adv(L,b,S,z,v,t,t+mpf(10)**6); ends.append('inf%s'%('+' if re(z)>0 else '-') if abs(z)>50 else ('-i' if abs(z+1j)<.1 else '+i' if abs(z-1j)<.1 else mp.nstr(z,4)))
    return mp.exp(1j*b*b/2-1j*b*v)*(arms[0]-arms[1]),ends
def direct(L,b):
    f=lambda z: mp.exp(1j*((z-b)**2/2-L.k*L.psi(z)))
    r=mp.expjpi(mpf(1)/4); old=mp.dps; mp.dps=22
    a,c=-4,b+4
    I=mp.quad(f,mp.linspace(a,c,int(c-a)*2+1))+mp.quad(lambda t:f(c+r*t)*r,mp.linspace(0,12,13))+mp.quad(lambda t:f(a-r*t)*r,mp.linspace(0,12,13))
    mp.dps=old; return I
if __name__=='__main__':
    for k in ('-1','-0.25','1'):
        L=Lens([quad(1,mpf(1))],k)
        print('=== kappa',k,'alpha',mp.nstr(-2*mpf(k),4))
        for b in BS:
            b=mpf(b); S=L.saddles(b); nr=sum(abs(im(s))<1e-30 for s in S); hit=[];up=0;d=[]
            for i,s in enumerate(S):
                if abs(im(s))<1e-30: continue
                if im(L.g(s,b))>0: up+=1; continue
                r=trace(L,b,S,i); h=[mp.nstr(re(x[0]),7) for x in r if x[1]]; hit+=h
                d.append('%s h=%s %s'%(mp.nstr(s,6),mp.nstr(b*im(L.g(s,b)),4),'HITS x='+h[0] if h else 'misses'))
            print('beta',mp.nstr(b,4),'real',nr,'h>0 saddles',up,'h<0 saddles',len(d),'CONTRIBUTING',len(hit),'|',' ; '.join(d),flush=True)
    print('--- change points')
    for k in ('-1','-0.25','-0.5','1'):
        L=Lens([quad(1,mpf(1))],k); g=[mpf(10)**(mpf(j)/30)*mpf('0.2') for j in range(82)]
        def sig(b):
            try: n=count(L,b)[0]
            except Exception: n='E'
            return (n,sum(abs(im(s))<1e-30 for s in L.saddles(b)))
        N=[sig(b) for b in g]; out=[('start 0.2',N[0])]
        for j in range(81):
            if N[j]!=N[j+1]:
                a,c=g[j],g[j+1]
                for _ in range(16):
                    m=(a+c)/2
                    if sig(m)==N[j]: a=m
                    else: c=m
                out.append((mp.nstr(c,6),N[j+1]))
        print('kappa',k,'(effective,real) from beta:',out,flush=True)
    print('--- integral check')
    for k,b in (('-1',2),('-1',3),('-1',5),('-0.25',1),('-0.25',2),('-0.25',3),('-0.25',5),('1',1),('1',3),('1',5)):
        L=Lens([quad(1,mpf(1))],k); b=mpf(b); S=L.saddles(b); I=direct(L,b)
        R=[s for s in S if abs(im(s))<1e-30]; C=sorted([s for s in S if abs(im(s))>1e-30 and im(L.g(s,b))<0],key=re)
        JR=[J(L,b,S,s) for s in R]; JC=[J(L,b,S,s) for s in C]; row=[]
        for m in range(len(C)+1):
            for sub in combinations(range(len(C)),m):
                t=JR+[JC[q] for q in sub]
                row.append(('real'+''.join('+c%d'%q for q in sub),mp.nstr(min(abs(I-sum(e*x[0] for e,x in zip(sg,t))) for sg in product((1,-1),repeat=len(t))),3)))
        print('kappa',k,'beta',mp.nstr(b,3),'|E|',mp.nstr(abs(I),6),'residuals',row,'thimble ends real',[x[1] for x in JR],'complex',[x[1] for x in JC],flush=True)
