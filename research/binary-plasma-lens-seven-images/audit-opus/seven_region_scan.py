"""Floating-point scout only (numpy roots of the septic P of family.md). Not a proof."""
import numpy as np,sys
def count(A,W,Bs,Cs):
    J=1-1/A
    v=np.polynomial.Polynomial([0,1]); best=0; tot=0; hits=[]
    from numpy.polynomial import polynomial as P
    r=np.array([2*W,1.0]); r2=P.polymul(r,r); r3=0
    for B in Bs:
        for C in Cs:
            Y=P.polyadd(r2,[0,0,C*C])
            E=P.polyadd(P.polyadd(P.polymul([-1,1],r2),4*J*P.polymul([W,1],[W,1])),[0,0,-(B*B+C*C)])
            M=4*J*P.polymul([0,1],P.polyadd(Y,W*W*r))
            p=P.polyadd(P.polysub(P.polymul(M,M),P.polymul([4*J,1],P.polymul(P.polymul(M,E),r))),4*J*P.polymul(Y,P.polymul(E,E)))
            p=p[:8]
            z=np.roots(p[::-1]); c=int(((abs(z.imag)<1e-9*abs(z)+1e-12)&(z.real>0)).sum())
            if c>best: best=c;hits=[]
            if c==best: hits.append((B,C))
    h=np.array(hits); return best,len(hits),h.min(0),h.max(0)
if __name__=='__main__':
    for A in (5.,6.,6.5,6.9,7.,7.5,8.,10.):
        for W in (3.95,3.99,4.001,4.03,4.1):
            b,n,lo,hi=count(A,W,np.arange(.02,1.0,.02),np.arange(4.9,5.5,.004))
            print(A,W,b,n,lo,hi,flush=True)
