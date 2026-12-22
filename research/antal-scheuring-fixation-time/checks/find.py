"""Untrusted proposals via a power series in x and decimal bisection."""
from decimal import Decimal as R, getcontext
getcontext().prec=75
def q(s):
    a=[R(1),-2*s]
    for i in range(2,180):
        a.append(s*(R('2.5')*a[-2]-2*a[-1])/i)
    return a
def moment(p,k=0):
    return sum(v/(i+k+1) for i,v in enumerate(p))
def conv(a,b):
    c=[R(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j]+=u*v
    return c
def slope(s):
    a=q(s)
    return moment(a)-s*(2*moment(a,1)-R('1.25')*moment(a,2))
lo,hi=R(2),R(3)
for _ in range(100):
    s=(lo+hi)/2
    if slope(s)>0: lo=s
    else: hi=s
s=(lo+hi)/2
a=q(s)
l=[v/(i+1) for i,v in enumerate(a)]
r=l[:]
for i in reversed(range(len(l)-1)): r[i]+=r[i+1]
t=moment(conv(conv(l,r),q(-s)))/r[0]
print(s,t)
for v,d in [(s,18),(t,14)]:
    j=int(v*10**d)
    print(R(j)/10**d,R(j+1)/10**d)
