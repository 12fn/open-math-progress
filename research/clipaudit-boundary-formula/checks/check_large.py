"""Second program for n>10^6: written separately from large.py. Uses freeB.txt (program B) and checks, on boxes in (ln n, z), that risk<=alpha.
Box: ln n in [l1,l2], z in [z1,z2]. b>=b1=0.075 l1+0.7 z1+1; risk(b1, e^l2)<=Q(z2) suffices. 40-digit mpmath, required with margin 1e-6 relative."""
import sys
from mpmath import mp
from files import data,num
if not __debug__: sys.exit("run without -O")
mp.dps=40
H=[mp.log(int(x)) for x in data('horizons.txt').read().split()]; T=[(int(l.split()[0]),[num(x) for x in l.split()[1:]]) for l in data('freeB.txt')]
Q=lambda z:mp.erfc(z/mp.sqrt(2))/2
def base(b): return max((t for t in T if mp.mpf(t[0])/10**6<=b),key=lambda t:t[0])[1]
def risk(b,l):
    row=base(b)
    if l<=H[-1]: return mp.mpf(min(x for x,h in zip(row,H) if h>=l))
    best=mp.inf; D=l-H[-1]
    for m in range(max(1,int(D*b/4)-1),int(D*b/4)+3):
        L=D/m; X=mp.exp(-b*b/2*mp.sech(L/4)**2); Y=X*(1-Q(b*mp.tanh(L/4)))
        best=min(best,sum(min(X,Y+mp.mpf('1.12')*mp.exp(-(H[-1]+k*L)/2)) for k in range(m)))
    return mp.mpf(row[-1])+best
zmax=mp.mpf('2.6522'); assert Q(zmax)<mp.mpf(1)/250
i=0; n=0; worst=0; l=mp.log(10**6); 
while 1+mp.mpf(75)/1000*l<mp.mpf('4.5'):
    i+=1; l2=H[i] if i<len(H) else l+mp.mpf('0.11'); z=mp.mpf(0)
    while z<zmax:
        b=1+mp.mpf(75)/1000*l+mp.mpf(7)/10*z
        if b>=mp.mpf('4.5'): break
        r=risk(b,l2); step=mp.mpf('0.32')
        while not Q(z+step)>=r*(1+mp.mpf(10)**-6): step/=2; assert step>1e-4,(l,z,r)
        worst=max(worst,r/Q(z)); z+=step; n+=1
    l=l2
row=base(mp.mpf('4.5')); assert row[-1]<0.0004
print('OK boxes',n,'worst risk/alpha at box corner',mp.nstr(worst,6),'closed end from ln n =',mp.nstr(l,6))
assert n==2253 and mp.nstr(worst,6)=='0.970728' and worst<1; print('ALL OK')
