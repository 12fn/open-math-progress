"""Formula G(n,alpha)=c1 lnln n+c2 z+c3 z^2+c4 (gparams.txt: four fractions); certified lower values for program A. z=z_alpha>=0; G is increasing in n and z."""
from fractions import Fraction as Fr
from normcert import iv,mp,ivf,zlow
from allalpha import zbig
from files import data,out,exe,num
C1,C2,C3,C4=[Fr(x) for x in data('gparams.txt').read().split()[:4]]; assert min(C1,C2,C3)>0
BMAX=11*10**6
_z={}
def zl(al):
    if al not in _z:
        _z[al]=zlow(al) if al>Fr(1,10**9) else zbig(al,False); assert _z[al]>=0
    return _z[al]
def Gl(lnn,al):
    """floor(10^6 G) from a lower interval for ln n"""
    z=zl(al); v=ivf(C1)*iv.ln(lnn)+ivf(C2*z+C3*z*z+C4); return int(mp.floor((v*10**6).a))
_l={}
def Glow(n,al):
    if n not in _l: _l[n]=iv.ln(iv.mpf(n))
    return Gl(_l[n],al)
