from mpmath import *
mp.dps=40
# my own reduction: integrate c2-section lengths over (y=-c3, x=c4) in polar slope form, numerically (no arctan)
L=lambda v:(v-mpf(2)/3)**2+mpf(1)/18
# P: section in c2 at (c3,c4): c2 in (lower, 1-c3-c4); lower = -(3c3+4c4)/2 if 8c4<=-3c3 else 9c3^2/(32c4)
def sec(y,x,mod):
    up=1+y-x
    if mod:
        if x<=0: return mpf(0)
        lo=9*y*y/(32*x)
    else: lo=(3*y-4*x)/2 if 8*x<=3*y else 9*y*y/(32*x)
    return max(up-lo,mpf(0))
# homogeneity: section = 1 - y*k(t) with x=t*y ; volume = ∫ dt ∫ y(1-yk)dy = ∫dt/(6k^2)
def k(t,mod):
    return -(1-t-(mpf(9)/(32*t) if (mod or 8*t>3) else (3-4*t)/2))
full=quad(lambda t:1/(6*k(t,0)**2),[-0.5+0,-0.4]) if 0 else None
# lower limit of t for P: k>0 => endpoint: k=(3-4t)/2-1+t=1/2-t>0 for t->-inf ok
Pv=quad(lambda t:1/(6*k(t,0)**2),[-inf,-10,-1,0,mpf(3)/8])+quad(lambda t:1/(6*k(t,0)**2),[mpf(3)/8,.4,.5,.6,.8,1,2,10,inf])
Mv=quad(lambda t:1/(6*k(t,1)**2),[0,.1,.2,.3,.375,.5,.6,.8,1,2,10,inf])
Fv=quad(lambda t:1/(6*k(t,0)**2),[0,mpf(3)/8])+Pv-quad(lambda t:1/(6*k(t,0)**2),[-inf,-10,-1,0,mpf(3)/8])
print('P',nstr(Pv,22),'M',nstr(Mv,22),'%',nstr(100*Mv/Pv,20))
H=lambda t:atan(t)+t/(1+t*t); s=sqrt(18); J=lambda v:9*s*H(s*(v-mpf(2)/3))
D=12+J(1)-J(0);A=9*s*pi/2-J(0); print('D/9',nstr(D/9,22),'A/9',nstr(A/9,22),nstr(100*A/D,20))
print('only F modified (c4>0), G conditional: ',nstr(Fv,15),nstr(100*Fv/Pv,12),'formula (D-3)/D',nstr(100*(D-3)/D,12))
print('only G modified:',nstr(100*(A+3)/D,12))
# simplified closed forms
print(nstr(12+27/s*0,5), 'J1',nstr(J(1),20),'J0',nstr(J(0),20))
print('J1 closed',nstr(9*s*(atan(sqrt(2))+sqrt(2)/3),20),'J0 closed',nstr(-9*s*(atan(2*sqrt(2))+2*sqrt(2)/9),20))
f=atan(sqrt(2));print('closed forms',nstr(42+27*sqrt(2)*(pi-f),20),nstr(12+27*sqrt(2)*(3*pi/2-2*f),20))
p=A/D
from scipy.stats import binom,norm
import math
P=float(p)
se=math.sqrt(P*(1-P)/1e4)*100
print('SE pts',se,'z',(95.3-100*P)/se,'P(X>=9525)',binom.sf(9524,10000,P),'P(X>=9530)',binom.sf(9529,10000,P),'lower tail equiv X<=',binom.cdf(9434,10000,P))
print('P obs>=9500', binom.sf(9499,10000,P))
box=9*(8+6*math.sqrt(2))*9
ph=1e6/101163869; print('paper volume of A-G from trials',ph*box,'+/-',ph*box*math.sqrt((1-ph)/1e6),'z',(ph*box-float(A/9))/(ph*box*math.sqrt((1-ph)/1e6)))
print('acc wide cuboid', float(D/9)/(18*4*(4+3*math.sqrt(2))*20), 'expected trials for 1e4', 1e4/(float(D/9)/(18*4*(4+3*math.sqrt(2))*20)))
