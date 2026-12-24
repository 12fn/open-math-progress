"""Program B, written separately from dpA.cpp. It imports nothing from the other programs. Another route: the FAIR walk stopped at s>=b sqrt t; the tied risk is
sum over first-passage points of (fair probability) * g, g(t,s)=2^t C(n-t,A-a)/C(n,A) (ratio of path probabilities).
Ordinary round-to-nearest doubles with an a-priori error bound: additions of nonnegative numbers and halving give a factor
(1+u) per step, g costs at most 8 roundings per step, so the relative error is below 12 n u (+ abs. underflow, < 1e-290).
Low states below -fl sqrt t (default fl=7.5) are dropped and their fair probability is counted as risk without the factor g (upper) or ignored (lower).
This is an upper bound because g(t,s)<=1 for such s: conditions (2) and (3) of proof.md hold there, so g does not decrease with n, and its limit is 1."""
import sys, math
import numpy as np
if not __debug__: sys.exit("run without -O")
U=2.0**-53
def thr(p,t,Q=10**6):
    """least s>=0 with s>=(p/Q) sqrt t, exactly"""
    x=p*p*t; q=Q*Q; r=math.isqrt((x+q-1)//q)
    while r*r*q<x: r+=1
    while r>0 and (r-1)**2*q>=x: r-=1
    return r
def riskB(n,end,p,fl=7.5,Q=10**6):
    A=(n+end)//2; D=n-A
    # y[k] = P(fair walk not stopped, S_t = top-2k)
    y=np.array([1.0]); top=0; hit=0.0; lost=0.0; g=1.0; gt=0; gs=0; m=0
    ga=0; gd=0      # g is known at the point (ga ups, gd downs)
    for t in range(1,n+1):
        z=np.empty(y.size+1); z[0]=y[0]; z[-1]=y[-1]; z[1:-1]=y[:-1]+y[1:]; z*=0.5
        top+=1; y=z
        if t>m:                    # thr is monotone in t: find the last t with the same threshold
            s=thr(p,t,Q); m=(s*s*Q*Q)//(p*p) if p else n
        if top>=s:
            a=(t+top)//2; d=t-a
            if a>A: g=0.0
            else:
                while ga<a: g=g*(2*(A-ga))/(A-ga+D-gd); ga+=1
                while ga>a: ga-=1; g=g*(A-ga+D-gd)/(2*(A-ga))
                while gd<d: g=g*(2*(D-gd))/(A-ga+D-gd); gd+=1
            if d<=D: hit+=float(y[0])*g
            y=y[1:]; top-=2
            if y.size==0: break
            assert top<s
        if t%256==0:
            cut=int((top+fl*math.sqrt(t))/2)+2
            if cut<y.size: lost+=float(y[cut:].sum()); y=y[:cut].copy()
        if t>=n-0: break
    e=12*n*U+1e-14
    return hit*(1-e), hit*(1+e)+lost*(1+e)*1.0000001+1e-290
