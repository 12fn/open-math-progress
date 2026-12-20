"""Pure integer verifier for the powers of two at valuations 11 and 12."""
from functools import lru_cache

@lru_cache(None)
def short(C,r,e):
    a=2**(e-2)
    critical=set()
    for k in range(e-2,2*e):
        T=2**k
        t=T//a
        for l in range(e):
            H=2**l
            J=2**(40+e-k-l)
            W=3*a//H
            for m2 in range(max(0,(2*C*t-W)//5),min(2*T,(2*C*t+W)//5)+1):
                d=2*C*t-5*m2
                if abs(d)>W:continue
                if not d:raise ValueError('integral orbit')
                sign=1 if d>0 else -1
                residue=(t*r-2*m2)%T
                step=residue&-residue if residue else T
                if J<=2*step*H:step=T
                # Take the extreme in each direction for a possible reversal.
                for side in (0,) if m2%2 else (-1,1):
                    m=m2//2-int(side==1)
                    if not 0<=m<T:continue
                    rho=0 if l and side*sign>0 else side
                    L=m//step*step
                    end=L+step if sign>0 else L
                    bias=(step-1)*(T if sign>0 else 0)-step*end
                    diff=sign*(5*m2+10*rho+5*d*t*H-10*end)
                    if diff<0:raise ValueError('short slope')
                    if diff:
                        if diff*J<=10*sign*bias+5*t*a:
                            raise ValueError('short margin')
                    else:
                        if l:raise ValueError('non-direct critical')
                        critical.add((d,t,bias))
    return critical

def check(C,r,h,Q,e):
    result=False
    for d,t,bias in short(C,r,e):
        # Sign of 4*d*delta + 2*t*h - 10*bias must oppose d.
        cap=(10*bias-2*t*h)*(1 if d>0 else -1)//(4*abs(d))
        if cap>=5*2**(e-2):raise ValueError('multiple displacements')
        if t>2:raise ValueError("unexpected critical phase")
        if Q<=cap:result=True
    return result
