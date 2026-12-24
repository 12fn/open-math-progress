"""Closed end for formula G, b=G>=11, n>=100 (proof.md section 9). D=b^2/2-1/2-ln(b y/4+1)+ln Q(z), y=ln n; need D>0.
Checks in interval arithmetic: (a) 11 c1-1-c1/11>0; (b) on y=ln 100: b>z always (discriminant), b'(b-1/b)>z+1/z for z>=z0; (c) D>0 on the curve b=11, 0<=z<=z0, by boxes in z."""
from fractions import Fraction as Fr
from normcert import iv,mp,ivf,Qiv
from allalpha import tailb
from gform import C1,C2,C3,C4
def Q(z): return Qiv(z).a if z<=8 else tailb(z)[0]
l0=iv.ln(iv.ln(iv.mpf(100))); K=ivf(C1)*l0+ivf(C4)
assert 11*C1-1-C1/11>0
assert (ivf((1-C2)**2)-4*ivf(C3)*K).b<0
z0=Fr(0)                                   # z0: least multiple of 1/100 with G(100,z)>=11
while (K+ivf(C2*z0+C3*z0*z0)).b<11: z0+=Fr(1,100)
# (b): b'>=c2+2 c3 z0=:s>1, b>z>=z0-1/100: s(b-1/b)-z-1/z >= (s-1)z-s/z-1/z>0 for z>=z0-1/100 as soon as it holds there (increasing in z)
z=z0-Fr(1,100); s=C2+2*C3*z; assert s>1 and (s-1)*z-(s+1)/z>0
m=None; z=Fr(0); h=Fr(1,50)
while z<z0:
    z2=z+h; ll=(11-ivf(C4)-ivf(C2*z+C3*z*z))/ivf(C1)      # largest lnln n on the box with b=11
    d=iv.mpf(121)/2-iv.mpf(1)/2-iv.ln(iv.mpf(11)/4*iv.exp(ll)+1)+iv.ln(iv.mpf(Q(z2))); assert d.a>0,(float(z),d); m=d.a if m is None else min(m,d.a); z=z2
print('z0',float(z0),'smallest D on b=11:',mp.nstr(mp.mpf(m),6)); print('ALL OK')
