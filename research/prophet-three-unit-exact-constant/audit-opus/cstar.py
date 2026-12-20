# Independent float/mpmath evaluation of c_* from eq (1), plus wider-box check
from mpmath import mp, mpf, exp, findroot, diff
mp.dps=30
Z=lambda t: exp(-t)
Dd=lambda t: Z(t)*(3+2*t+t**2/2)
def inner(c, xlo=0, xhi=mpf('1.54'), llo=2, lhi=3):
    # maximize A_c(x)+x*B_c(l): B maximized independently of x (x>=0)
    import mpmath
    B=lambda l: Z(l)*(c-Dd(l))
    # golden section on l
    def gs(f,a,b,it=200):
        g=(mp.sqrt(5)-1)/2
        for _ in range(it):
            c1=b-g*(b-a); c2=a+g*(b-a)
            if f(c1)>f(c2): b=c2
            else: a=c1
        return (a+b)/2
    l=gs(B,mpf(llo),mpf(lhi)); Bs=B(l)
    A=lambda x: Z(x)*(2*c-Dd(x))+x*Bs
    x=gs(A,mpf(xlo),mpf(xhi))
    return 4-3*c+A(x), x, l
M=lambda c: inner(c)[0]
c=findroot(M, mpf('1.4594'))
print('c*',c,'rho',1/c, inner(c)[1:])
# check that a larger rectangle (x in [0,l], l in [0,10]) gives the same max at c*
import itertools
best=-1
for i in range(0,401):
  for j in range(0,401):
    x=mpf(i)/40; l=mpf(j)/40
    if x>l: continue
    val=4-3*c+Z(x)*(2*c-Dd(x))+x*Z(l)*(c-Dd(l))
    if val>best: best=val;arg=(x,l)
print('coarse grid max over 0<=x<=l<=10 at c*:',best,arg)
