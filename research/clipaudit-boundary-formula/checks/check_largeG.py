"""Second program for formula G, n>10^6, separate from largeG.py: boxes in (ln n, z), 50-digit mpmath, table freeGB.txt (program B).
On [l1,l2]x[z1,z2]: b=G(l1,z1); need risk(b,e^l2)<=Q(z2) with relative margin 1e-6. Lemma 5 is used one block at a time while T<1e9*T0, then with one common bound."""
import sys
from mpmath import mp
from files import data,num
if not __debug__: sys.exit("run without -O")
mp.dps=50
C=[mp.mpf(int(x.split('/')[0]))/int((x+'/1').split('/')[1]) for x in data('gparams.txt').read().split()[:4]]
H=[mp.log(int(x)) for x in data('horizons.txt').read().split()]; T=sorted((mp.mpf(int(l.split()[0]))/10**6,[num(x) for x in l.split()[1:]]) for l in data('freeGB.txt'))
Q=lambda z:mp.erfc(z/mp.sqrt(2))/2
G=lambda l,z:C[0]*mp.log(l)+C[1]*z+C[2]*z*z+C[3]
def row(b):
    r=None
    for q,v in T:
        if q<=b: r=v
        else: break
    assert r; return r
def risk(b,l):
    v=row(b)
    if l<=H[-1]: return mp.mpf(min(x for x,h in zip(v,H) if h>=l))
    D=l-H[-1]; best=mp.inf
    for L0 in (4/b,3/b,2/b):
        m=int(mp.ceil(D/L0)); L=D/m; X=mp.exp(-b*b/2*mp.sech(L/4)**2); Y=X*(1-Q(b*mp.tanh(L/4))); k0=min(m,int(20/L)+1)
        s=sum(min(X,Y+mp.mpf('1.12')*mp.exp(-(H[-1]+k*L)/2)) for k in range(k0))
        if m>k0: s+=(m-k0)*min(X,Y+mp.mpf('1.12')*mp.exp(-(H[-1]+k0*L)/2))
        best=min(best,s)
    out=mp.mpf(v[-1])+best      # union bound; below: Harris product bound (Lemma 6)
    if b<5:
        for L0 in (6/b,5/b,4/b,3/b):
            m=int(mp.ceil(D/L0)); L=D/m; X=mp.exp(-b*b/2*mp.sech(L/4)**2); q=min(X,X*(1-Q(b*mp.tanh(L/4)))+Q(b)+mp.mpf('1.12')*mp.exp(-H[-1]/2))
            out=min(out,1-(1-mp.mpf(v[-1]))*(1-q)**m)
    return out
i=n=0; l=mp.log(10**6); worst=0
while G(l,0)<11:
    i+=1; l2=H[i] if i<len(H) else l*mp.mpf('1.0125'); z=mp.mpf(0); step=mp.mpf('0.2')
    while True:
        b=G(l,z)
        if b>=11: break
        r=risk(b,l2)*(1+mp.mpf(10)**-6); step*=2
        while not Q(z+step)>=r: step/=2; assert step>1e-4,(l,z,r,Q(z))
        worst=max(worst,r/Q(z)); z+=step; n+=1
    l=l2
print('blocks',i,'boxes',n,'worst risk/alpha at the corner',mp.nstr(worst,6),'end ln n =',mp.nstr(l,8)); assert (i,n,mp.nstr(worst,4))==(1030,11576,'0.9757') and worst<1; print('ALL OK')
