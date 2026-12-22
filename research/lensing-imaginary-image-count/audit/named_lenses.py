from ref_trace import *
i=mpc(0,1)
def quad(d,c): # c/(z^2+d^2)
    return (-i*d,[c/(-2*i*d)])
def simG(k):
    P=[]
    for z in polyroots([mpf(1)/8,0,mpf(1)/2,0,1],maxsteps=500,extraprec=200):
        if im(z)<0: P.append((z,[1/(z+z**3/2)]))
    return Lens(P,k,name='G k=%s'%k)
def shared(poles): return poles
T=[]
for k in ['1','-1','5','-5','0.2','-0.2','30','-30']:
    T.append((Lens([quad(1,mpf(1))],k,name='R k='+k),2)); T.append((simG(k),4))
for k in ['1','-1','10','-10']:
    T.append((Lens([quad(1,mpf(4)/3),quad(2,-mpf(4)/3)],k,name='4/((1+z2)(4+z2)) k='+k),2))
T.append((Lens([quad(1,mpf(1)),quad(2,mpf(4))],1,name='b=4'),4))
T.append((Lens([quad(1,mpf(1)),quad(2,mpf(2))],1,name='b=2 k=1'),3))
T.append((Lens([quad(1,mpf(1)),quad(2,mpf(2))],-1,name='b=2 k=-1'),None))
T.append((Lens([(-i,[mpc(-1)])],1,name='-2z/(1+z2)'),2))
T.append((Lens([(-i,[mpc(-1)])],-1,name='-2z/(1+z2) k=-1'),2))
def inv(f,m,p):  # principal coeffs c1..cm of f(z)/(z-p)^m by Taylor
    from mpmath import taylor
    t=taylor(f,p,m-1); return [t[m-1-j] for j in range(m)]
for k in (1,-1):
    T.append((Lens([(-i,inv(lambda z:(1-z+z*z)/(z-i)**2,2,-i))],k,name='dbl (1-z+z2)/U2 k=%d'%k),3 if k==1 else None))
    T.append((Lens([(-i,inv(lambda z:1/(z-i)**2,2,-i))],k,name='1/U2 k=%d'%k),2 if k==1 else None))
    T.append((Lens([(-i,inv(lambda z:4/((z-i)**2*(z*z+4)),2,-i)),(-2*i,[4/((1-4)**2*(-4*i))])],k,name='4/(U2V) k=%d'%k),2 if k==1 else None))
    T.append((Lens([(-i,inv(lambda z:1/(z-i)**3,3,-i))],k,name='1/U3 k=%d'%k),3 if k==1 else None))
if __name__=='__main__':
    x=mpf('0.37')
    print('psi checks',mp.nstr(T[0][0].psi(x)*(1+x*x),20),mp.nstr(T[1][0].psi(x)*(1+x*x/2+x**4/8),20),mp.nstr(T[16][0].psi(x)*(1+x*x)*(4+x*x),20),
      [mp.nstr(L.psi(x),12) for L,_ in T[-4:]],mp.nstr((1-x+x*x)/(1+x*x)**2,12),mp.nstr((1+x*x)**-2,12),mp.nstr(4/(1+x*x)**2/(4+x*x),12),mp.nstr((1+x*x)**-3,12))
    for L,e in T:
        row=[]
        for b in ['0.5','3','10','30','1e2','1e3','1e5','1e8','1e12']:
            try:
                N,E,S=count(L,b)
                n,K,ok=rule(L,b); row.append('%s:%d%s'%(b,N,'' if (n==N and same(E,K)) else '(rule %d%s)'%(n,'' if ok else ' unclustered')))
            except Exception as ex: row.append('%s:ERR %r'%(b,ex))
        print(L.name,'| claim',e,'|',' '.join(row),flush=True)
