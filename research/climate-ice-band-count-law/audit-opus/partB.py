"""Direct shooting of exact profiles; Richardson extrapolation gives A+-, R, C, odd limit with NO asymptotic formula."""
from hp import *
from multiprocessing import Pool
mod=Mod(); Tps,Qs=qstar(mod,-39.0158,297.3912); c=mod.c
def even(m,s,zero=None):
    """zero=None: profile at Q*, unknown (T0dev, Tp). zero=n: n-th crossing exactly at the coast, unknown (T0dev,Tp,Q)."""
    A=mpf('2.2') if s>0 else mpf('2.34')
    if zero is None:
        def F(z):
            o=ocean(mod,z[1],Qs,c); l=land(mod,mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,m,Qs,c); return [l[0]-o[1],(l[1]-o[2])/m]
        z=newton(F,[A,Tps]); 
        l=land(mod,mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,m,Qs,c); assert l[2]<c and (l[0]-mod.hl)*s*(-1)**m>0
        return z[0]
    n=zero
    def F(z):
        o=ocean(mod,z[1],z[2],c); l=land(mod,mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,n,z[2],c+mpf('1e-3')*0+c*0)
        return [l[2]-c,(l[4]-o[2])/m,o[1]-mod.hl]
    sg=s*(-1)**(n-1)  # sign on arc ending at coast; flux there = -sg => Phi=-sg.. => Q shift sign
    z=newton(F,[A*(mpf(m)/(n-.5))**2,Tps,Qs-sg*mpf('9.1')/m]); return z[2]
def full(N,sL,Q=None,al=0,dbl=False):
    """general nonsymmetric whole-sphere profile: unknown left pole temp, right pole temp (Q, alpha for the double contact)"""
    def F(z):
        q,a=(z[2],z[3]) if dbl else (Q,al)
        bl,br=sin(mod.ang-a),sin(mod.ang+a)
        o=ocean(mod,z[0],q,bl); p=ocean(mod,z[1],q,br)
        if dbl:
            l=land(mod,-bl,mod.hl,-o[2],sL,N+1,q,br); return [o[1]-mod.hl,p[1]-mod.hl,(l[2]-br),(l[4]-p[2])/N]
        l=land(mod,-bl,o[1],-o[2],sL,N,q,br); return [l[0]-p[1],(l[1]-p[2])/N]
    return F
def job(t):
    k=t[0]
    if k=='A': return t,even(t[1],t[2])
    if k=='W':
        a=even(t[1],t[2],t[1]); b=even(t[1],t[2],t[1]+1); return t,abs(a-b)*t[1]
    if k=='O':
        N,sL=t[1:]; F=full(N,sL,Qs)
        # initial coast offsets: turn at coast
        Tg=[]
        bp={1:mpf('3.3189'),-1:mpf('1.7696')}
        for s in (sL,sL*(-1)**N):
            y=s*bp[s]*4/mpf(N)**2
            Tg.append(findroot(lambda u:ocean(mod,u,Qs,c)[1]-mod.hl-y,(Tps,Tps+mpf(10)**-4)))
        z=newton(F,Tg); o=ocean(mod,z[0],Qs,c); l=land(mod,-c,o[1],-o[2],sL,N,Qs,c)
        assert l[2]<c and abs(z[0]-z[1])>1e-9
        return t,((l[3]-mod.hl)*mpf(N)**2/4, (o[1]-mod.hl)*mpf(N)**2/4,(l[0]-mod.hl)*mpf(N)**2/4)
    if k=='D':
        N,sL,sa=t[1:]; F=full(N,sL,dbl=True)
        a0=sa*mpf('.17353')/(N+1.3); z=newton(F,[Tps,Tps,Qs,a0])
        return t,(z[3],z[2]-Qs)
if __name__=='__main__':
    ms=(20,40,80,160); jobs=[('A',m,s) for m in ms for s in (1,-1)]+[('W',m,s) for m in ms for s in (1,-1)]+[('O',N,s) for N in (41,81,161,321) for s in (1,-1)]
    jobs+=[('D',N,s,-1) for N in (39,79,159,319) for s in (1,)]+[('D',N,s,-s) for N in (40,80,160,320) for s in (1,)]
    res={}
    with Pool(4) as p:
        for t,v in p.imap_unordered(job_safe:=job,jobs):
            res[t]=v; print(t,mp.nstr(v,16) if isinstance(v,mp.mpf) else [mp.nstr(u,14) for u in v],flush=True)
    def rich(xs,f0):  # Richardson, errors in powers q=2^-p for given p list
        t=list(xs)
        for p in f0: t=[(2**p*t[i+1]-t[i])/(2**p-1) for i in range(len(t)-1)]
        return t
    for k,n in (('A','A'),('W','R')):
        for s in (1,-1): print(n,s,'extrapolated',[mp.nstr(u,14) for u in rich([res[k,m,s] for m in ms],[2,3])])
