"""Second program, written separately from check.py (no common code). Only json/constants are shared.
Tree functions are polynomials with integer coefficients (scaled by 2^300), evaluated exactly at dyadic points.
It evaluates every weighted rule at points (tau1,tau2) and with the trapezoid rule in s, so it gives the value of the
margin itself (no upper bounds on cells): it must not be below 0.0002.
usage: verify2.py SECONDS [SEED]   rules are taken in random order until the time is over"""
import json, math, os, random, sys, time
import numpy as np
from functools import lru_cache
D_=os.path.dirname(os.path.abspath(__file__)); CT=json.load(open(D_+'/certificate.json')); CO=json.load(open(D_+'/constants.json')); T0=time.time()
B=300; ONE=1<<B; LAM=math.exp(-2)
# ---- polynomials
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return [v>>B for v in r]
def lin(*t):
    n=max(len(p) for _,p in t); r=[0]*n
    for c,p in t:
        for i,v in enumerate(p): r[i]+=c*v
    return r
def integ(a): return [0]+[v//(i+1) for i,v in enumerate(a)]
def at1(a): return sum(a)
def tail(a): p=integ(a); r=[-v for v in p]; r[0]+=at1(p); return r      # int_t^1 a
U1=[ONE]
def prod(l,skip=None):
    r=U1
    for i,p in enumerate(l):
        if i!=skip: r=mul(r,p)
    return r
@lru_cache(None)
def kids(s):
    """children strings of a tree in bracket notation"""
    out=[];d=0;st=1
    for i in range(1,len(s)-1):
        d+=1 if s[i]=='(' else -1
        if d==0: out.append(s[st:i+1]); st=i+1
    return out
class Br: pass
def assemble(ch):
    p=[lin((1,U1),(-1,c.a)) for c in ch];q=[lin((1,U1),(-1,c.b)) for c in ch];z=[lin((1,U1),(-1,c.a),(-1,c.b)) for c in ch]; X,Y,Z=prod(p),prod(q),prod(z)
    return X,Y,Z,[(prod(p,i),prod(q,i),prod(z,i)) for i in range(len(ch))]
@lru_cache(None)
def br(s):
    ch=[br(c) for c in kids(s)]; X,Y,Z,L=assemble(ch); r=Br(); W=lin((1,Y),(-1,Z)); r.a=integ(X);r.b=integ(W); u=[(1,X),(-1,Z)];w=[(1,W)]; q=at1(integ(lin((1,U1),(-1,X),(-1,Y),(1,Z))))
    for c,(x,y,zz) in zip(ch,L):
        yz=lin((1,y),(-1,zz)); u+=[(-1,mul(x,c.ia)),(1,mul(zz,c.ib))]; w+=[(-1,mul(yz,c.ib))]; q+=c.q+at1(integ(lin((1,mul(c.ia,x)),(1,mul(c.ib,yz)))))
    r.ia=tail(lin(*u));r.ib=tail(lin(*w));r.q=q;r.n=s.count('('); return r
@lru_cache(30000)
def func(K):
    """integrands of tau1, tau2, min and the three products; vertices, constant"""
    ch=[br(c) for c in K]; X,Y,Z,L=assemble(ch); f1=[(1,X)];f2=[(1,Y)];f3=[(-1,Z)]
    for c,(x,y,z) in zip(ch,L): f1.append((-1,mul(x,c.ia)));f2.append((-1,mul(y,c.ib)));f3.append((1,mul(z,c.ib)))
    return lin(*f1),lin(*f2),lin(*f3),X,Y,lin((1,Y),(-1,Z)),sum(c.n for c in ch),ONE+sum(c.q for c in ch)
# ---- points: s nodes (dyadic) and tau nodes among them
sn=sorted({0}|{round(2**16*x) for x in np.geomspace(.0005,.2,90)}|{round(2**16*x) for x in np.linspace(.2,1,70)}); SI=sn; s_=np.array(sn)/2**16; ns=len(sn); tq=sorted(set(range(0,ns,5))|{0,1,2,ns-1}); tau=s_[tq]
def evalp(p):
    out=[]
    for k in SI:
        r=0
        for v in reversed(p): r=((r*k)>>16)+v
        out.append(r)
    return np.array([r/ONE for r in out])
# ---- constants and functionals
TS=np.array(CO['t']);CV=np.array(CO['C']);KP=CO['kappa'];GAM=CO['gamma']; NM=[(q,k) for q,K in (('c+',(2,3,5,8,14)),('c-',(2,3,5,8,14)),('d+',(1,2)),('d-',(1,2)),('e+',(1,2,4,7)),('e-',(1,2,4,7))) for k in K]
def con(name,k,s):
    i=NM.index((name,k)); x=np.log(TS[::-1]); y=np.log(CV[::-1,i]); s=np.asarray(s,float); r=np.empty_like(s); a=s<TS[-1];b=s>TS[0];m=~a&~b; r[a]=CV[-1,i]*(TS[-1]/np.maximum(s[a],1e-300))**GAM; r[b]=KP[i]*(1-s[b]); r[m]=np.exp(np.interp(np.log(s[m]),x,y)); return r
gx,gw=np.polynomial.legendre.leggauss(60); gx=(gx+1)/2;gw=gw/2
def psi(th,eta):
    eta=np.maximum(eta,1e-14); g=np.log1p(eta)/eta; x=np.where(th*g<1,-np.log(np.minimum(th*g,1))/g,0.); return np.maximum(x-th*np.expm1(x*g),0)
def Ftab(k,th):
    """A(tau,s): th*(tau/s)^k for tau<=s, mean of psi for tau>s ; rows tau, columns s"""
    z=gx**(1/k); fb=np.array([gw@psi(th,(s*(1-z)/max(1-s,1e-13))) for s in s_]); R=np.zeros((len(tau),ns))
    for i,t in enumerate(tau):
        for j,s in enumerate(s_):
            if j==0: continue
            R[i,j]=th*(t/s)**k if t<=s else fb[j]
    return R
ED=np.r_[0,np.geomspace(TS[-1],.2,86),np.linspace(.2,1,57)[1:]]; GR=np.array(CT['groups']); cell=np.clip(np.searchsorted(ED,s_,side='right')-1,0,len(ED)-2); grp=GR[cell]
OP=[]
for o in CT['options']:
    d={}
    for sg in '+-':
        ss=np.maximum(s_,1e-9); ss[-1]=1-1e-9
        d['X'+sg]=[Ftab(k,th)*con('d'+sg,k,ss) for k,th in o['X']]; d['Y'+sg]=[Ftab(k,th)*con('c'+sg,k,ss) for k,th in o['W']]; d['W'+sg]=[Ftab(k,th)*con(q+sg,k,ss) for q,k,th in o['Z']]
        for v in ('X','Y','W'):
            for M in d[v+sg]: M[:,0]=0; M[:,-1]=M[:,-2]
    OP.append({k:np.array(v) for k,v in d.items()})
tw=np.zeros(ns); tw[1:]+=np.diff(s_)/2; tw[:-1]+=np.diff(s_)/2
le=(tau[:,None]<=s_[None,:]+1e-15)
def margin(K,rule,w,o):
    f=func(K); P=[[(1<<20,f[i])] for i in range(6)]; n=f[6]*(1<<20); q=f[7]*(1<<20)
    for K2,m in rule:
        g=func(K2); [P[i].append((-m,g[i])) for i in range(6)]; n-=m*g[6]; q-=m*g[7]
    P=[lin(*p) for p in P]; G=[evalp(integ(p))[tq]/2**20 for p in P[:3]]; D=[evalp(p)/2**20 for p in P[3:]]
    nt=len(tq); mn=np.minimum(np.arange(nt)[:,None],np.arange(nt)[None,:]); R=LAM*n/2**20-q/ONE/2**20+G[0][:,None]+G[1][None,:]+G[2][mn]
    for nm_,Dv in zip('XYW',D):
        for sg,v in (('+',np.maximum(Dv,0)),('-',np.maximum(-Dv,0))):
            T_=OP[o][nm_+sg]; vv=v*tw
            if w is None:
                if nm_=='Y': C=np.einsum('oms,s,ts->omt',T_,vv,le); C=C[C.reshape(len(C),-1).max(1).argmin()].T
                else: C=T_@vv; C=C[C.max(1).argmin()]
            else:
                W=(np.array(w[nm_+sg])/1024)[:,grp]
                C=np.einsum('oms,os,s,ts->mt',T_,W,vv,le).T if nm_=='Y' else np.einsum('oms,os,s->m',T_,W,vv)
            R=R-(C[:,None] if nm_=='X' else C if nm_=='Y' else C[mn])
    return float(R.min())
def srt(s):
    """canonical bracket string: children sorted"""
    return '('+''.join(sorted(srt(c) for c in kids(s)))+')'
def part3(lim,rng):
    """coverage, and random root multisets with the deletion rule: many leaves, many arms, also beyond the finite list"""
    J=CT['J']; E=[srt(e) for e in CT['exceptional']]; arms=['('*j+')'*j for j in range(1,J+2)]+['('*j+e+')'*j for e in E for j in range(J+1)]; arms=[srt(a) for a in arms]; assert len(set(arms))==len(arms)
    have={tuple(sorted((srt(a),srt(b)))) for a,b,_,_,_ in CT['pairs']}; opn={(a,b) for a in arms for b in arms if tuple(sorted((a,b))) not in have}; ty=sorted({a for p in opn for a in p},key=lambda a:(a.count('('),a)); roots={srt(r[0]) for r in CT['roots']}
    print('3. arms',len(arms),'pairs',len(arms)*(len(arms)+1)//2,'open pairs',len({tuple(sorted(p)) for p in opn}),'types',len(ty)); T1=time.time(); n=0;low=(9,None);bad=0;big=0
    while time.time()-T1<lim:
        q=[rng.choice(ty)]; size=rng.choice([2,3,4,5,6,8,10,12,15,18,22]); tr=0; heavy=rng.random()<.5
        while len(q)<size and tr<200:
            tr+=1; a=rng.choice(q if heavy and rng.random()<.6 else ty)
            if all((a,b) in opn for b in q): q.append(a)
        S=srt('('+''.join(q)+')')
        if len(q)<2 or S in E or S in roots: continue
        best=-9
        for a in sorted(set(q),key=len):
            r=q[:]; r.remove(a); best=max(best,margin((S,),[((srt('('+''.join(r)+')'),),1<<20)],None,0))
            if best>=2e-4: break
        n+=1; big+=len(q)>17
        if best<low[0]: low=(best,S)
        if best<2e-4: bad+=1; print('   below:',S,best)
    print('   random root multisets with the deletion rule:',n,', with more than 17 arms:',big,', below 0.0002:',bad,', smallest %.5f'%low[0],low[1],'time %.0f'%(time.time()-T0)); return bad
if __name__=='__main__':
    lim=float(sys.argv[1]) if len(sys.argv)>1 else 200; rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    q=br('('+'()'+'(())'+'(())'+')').q; print('Q(1,2,2)*24 =',q*24/ONE)
    # 1. the differential inequalities at random points: left side minus the best right side over options (scale free)
    IN={n:i for i,n in enumerate(NM)}; wst=9
    for _ in range(3000):
        i=rng.randrange(len(NM)); nme,k=NM[i]; j=rng.randrange(1,len(TS)-1); lo_,hi_=TS[j+1],TS[j]; t=lo_+(hi_-lo_)*rng.uniform(.02,.98); c=lambda n,kk:float(con(n,kk,np.array([t]))[0]); v=c(nme,k); w=v*CO['g'][j][i]; sg=1 if nme[1]=='+' else -1; ot='-' if sg>0 else '+'
        Ps=lambda kk,p,vt:float(gw@psi(vt*gx**(p/kk),t*(1-gx**(1/kk))/(1-t)))
        if nme[0]=='c': rhs=min(sg+c('c'+ot,m)*Ps(m,k+2-m,(k*v+w)/(m*c('c'+ot,m))) for m in (2,3,5,8,14) if m<=k+2); res=(w-2*v)/(k+2)-rhs
        elif nme[0]=='e': rhs=max(0,min(sg+c('c'+ot,m)*Ps(m,k+1-m,(k*v+w)/(m*c('c'+ot,m))) for m in (2,3,5,8,14) if m<=k+1)); res=(w-v)/(k+1)-rhs
        else:
            tot=k*v+w; best=1e9; Z=[('e'+nme[1],m) for m in (1,2,4,7) if m<=k+1]+[('c'+nme[1],m) for m in (2,3,5,8,14) if m<=k+1]
            for m in (1,2):
                for (b,m2) in Z:
                    for z in np.linspace(.1,.95,18): P1=c('d'+ot,m)*Ps(m,k+1-m,z*tot/(m*c('d'+ot,m))); P2=c(b,m2)*Ps(m2,k+1-m2,(1-z)*tot/(m2*c(b,m2))); best=min(best,max(P1+P2,sg+P1+(1-z)*tot/(k+1)))
            res=(w-v)/(k+1)-best
        wst=min(wst,res/(1+v))
    print('1. differential inequalities at 3000 random points: smallest reserve/(1+c) = %.2e'%wst,'time %.0f'%(time.time()-T0),flush=True)
    R=[((a,b),[(tuple(x),m) for x,m in ks],w,o) for a,b,ks,w,o in CT['pairs']]+[((s,),[(tuple(x),m) for x,m in ks],w,o) for s,ks,w,o in CT['roots']]; rng.shuffle(R); low=(9,None); n=0; T1=time.time(); neg=0
    for K,ks,w,o in R:
        if time.time()-T1>lim: break
        m=margin(K,ks,w,o); n+=1; neg+=m<2e-4
        if m<low[0]: low=(m,K)
    print('2. rules evaluated: %d of %d; below 0.0002: %d; smallest margin %.6f for'%(n,len(R),neg,low[0]),low[1],'time %.0f'%(time.time()-T0),flush=True)
    bad=part3(lim,rng); sys.exit(neg>0 or wst<0 or bad>0)
