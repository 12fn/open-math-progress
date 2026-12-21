"""Tests the hypothesis A>=6 of family.md, section 'Four images off the vertical axis'.
Exact rational arithmetic, standard library only. A=a^2+1, j=A-1."""
from fractions import Fraction as Q
from math import isqrt
def onaxis_max_test(A,w,out=True):
    """Source (0,b), b>0.  Images: x=0 solutions of f(y)=y(1+2w/(A+y^2))=b (at most 3, all y>0),
    and x!=0 solutions, two (+-x) for each positive root k of (j+b^2)k^2-wk+1=0 with j(1-k)^2-wk>0.
    So >3 images needs 4(j+b^2)<=w^2.  3 axis images need f(sqrt(q-A))<=b<=f(sqrt(p-A)).
    Returns certified lower bound of 4(j+f(sqrt(q-A))^2)-w^2 : if >0, no axis source has 7 images."""
    j=A-1
    # q=w+sqrt(w^2-4Aw), rational upper/lower enclosure
    D=w*w-4*A*w; s=10**12
    n=(D*s*s); r=isqrt(n.numerator//n.denominator); lo,hi=Q(r,s),Q(r+1,s)
    vals=[]
    # f(y)^2=(q-A)(1+2w/q)^2; bound below termwise over q in [w+lo,w+hi]
    ql,qh=w+lo,w+hi
    f2=(ql-A)*(1+2*w/qh)**2
    v=4*(j+f2)-w*w
    if out: print('A=%s w=%s: w/4A=%.5f  min over 3-image window of 4(j+b^2)-w^2 >= %.4f  %s'%(A,w,float(w/(4*A)),float(v),'NO 7-image axis source' if v>0 else 'inconclusive'))
    return v
if __name__=='__main__':
    print('At w=4A: 4(j+b*^2)<w^2  <=>  4A^2-28A+1>0  <=> A>(7+4sqrt3)/2=6.9641')
    for A in (6,Q(13,2),Q(69,10),7,8,10):
        A=Q(A); w=4*A; b2=3*A*(1+2*w/(4*A))**2
        print('  A=%s'%A,' w^2-4(j+b*^2)=',w*w-4*(A-1+b2),' 4A^2-28A+1=',4*A*A-28*A+1)
    for A,ws in ((Q(6),(Q(241,10),Q(245,10),Q(25),Q(26),Q(27),Q(30))),(Q(13,2),(Q(261,10),Q(265,10),Q(27))),(Q(69,10),(Q(277,10),))):
        for w in ws: onaxis_max_test(A,w)
