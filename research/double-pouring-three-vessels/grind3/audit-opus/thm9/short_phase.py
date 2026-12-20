# Exhaustive check of the Section 10.2 short-phase case analysis (branch t<16 or t<=2^s).
# For each (t,d,H,event) compute exact margin of A=m'+rho+d t H nu/2 (at nu=5) beyond nesting endpoint.
from fractions import Fraction as F
def v2(x):
    x=abs(x); c=0
    while x%2==0: x//=2; c+=1
    return c
bad=[]; eq=[]
for kt in range(0,13):
    t=2**kt
    for d in range(-3000,3001):
        if d==0 or (14*t-d)%5: continue
        m2=(14*t-d)//5
        s=1+v2(d)
        if not (t<16 or t<=2**s): continue
        mp=F(m2,2)
        val=7*t-2*m2
        for kH in range(0,14):
            H=2**kH
            if abs(d)*H>3*2**20: continue   # a up to 2^20 effectively; T huge
            events=[]
            if m2%2==0:
                if H==1: events=[(mp-1,F(1)),(mp,F(-1))]
                else: events=[(mp-1,('open0',1)),(mp,(-1,'open0'))]
            else:
                events=[(mp-F(1,2),F(0))]
            for m,rho in events:
                if m<0: continue
                P = 2**v2(val) if val!=0 else None
                if P is None: L=0;top=None  # P=T: interval [0,T], T huge
                else: L=P*(m//P)
                if isinstance(rho,tuple):
                    lo,hi=rho; lo=F(0) if lo=='open0' else F(lo); hi=F(0) if hi=='open0' else F(hi)
                else: lo=hi=rho
                tol=F(t*abs(d),10000)
                if d>0:
                    A=mp+lo+F(d*t*H,2)
                    if P is None: bad.append((t,d,H,m,'P=T d>0')); continue
                    marg=A-(L+P)
                else:
                    A=mp+hi+F(d*t*H,2)
                    if P is None: marg=-A  # lower endpoint 0
                    else: marg=L-A
                if marg==0: eq.append((t,d,H,m,str(rho),P,L))
                elif marg<=tol: bad.append((t,d,H,m,str(rho),P,L,str(marg)))
print("equalities",eq)
print("bad",bad[:30],len(bad))
