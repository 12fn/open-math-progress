"""Bonus: does the *fourth* step (n=16) have the same dynamical sign? Floating point only."""
from ref_check import *
import random
random.seed(2)
F=mpf('-3.01'); s=sqrt(-1-2*F); base=[(-1+s)/2,(-1-s)/2]*2
V=nul(jac([(-1+sqrt(5))/2,(-1-sqrt(5))/2]*2))
def sub(base,V,F,k):
    for amp in ['0.02','0.05','0.1','0.2','0.3']:
        c=newton([x+mpf(amp)*v for x,v in zip(base,V)],F)
        if c and dist(c,shift(c,k//2))>1e-3: return c
u=sub(base,V,F,4); k=4
al,be,_,_,_=normal_form([(-1+sqrt(5))/2,(-1-sqrt(5))/2]*2); print('step 2 alpha,beta',mp.nstr(al,8),mp.nstr(be,8),'supercritical' if al*be>0 and be<0 else 'subcritical' if al*be>0 else 'opens other way')
step=[mpf(1)/100,mpf(1)/200,mpf(1)/500]
for lev in range(3,6):
    prev=det(odd(u,k)[1]);h=step[lev-3]
    while True:
        F2=F-h; u2=newton(u,F2); d=det(odd(u2,k)[1])
        if d*prev<0: break
        F,u,prev=F2,u2,d
    a,b,ha,hb=F,F2,prev,d
    for _ in range(12):
        c=b-hb*(b-a)/(hb-ha); a,ha=b,hb; b=c; hb=det(odd(newton(u,b),k)[1])
        if abs(b-a)<mpf(10)**-30: break
    P=newton(u,b)*2; al,be,qd,q,_=normal_form(P)
    kind='opens toward F<F*' if al*be>0 else 'opens toward F>F*'
    print('step',lev,'n',2*k,'F*',mp.nstr(b,15),'alpha',mp.nstr(al,8),'beta',mp.nstr(be,8),kind,'subcritical' if be>0 else 'supercritical','eigs>0:',sum(mp.re(z)>mpf(10)**-15 for z in ev(P)))
    F=b-mpf(1)/200/(4**(lev-3)); am=sqrt((b-F)*al/be); par=newton(u,F)*2
    u=newton([x+am*y for x,y in zip(par,q)],F); k*=2
    assert dist(u,shift(u,k//2))>1e-3
