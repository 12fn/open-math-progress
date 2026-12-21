"""All checks here are independent of the discovery programs."""
import sys
import cyclic
sys.path[:0]=['base','base/base']
from certify import A, Identity, check_endpoints, check_near
sys.path.insert(0,".")
if not __debug__:raise RuntimeError('Assertions required')

def cyclic_case(r,h,n0):
    n=A(1,n0);t=2*n+h
    k=5*t+(5*r+19)//18-1
    H=9*t+r//2;N=H-2*t
    assert t>=2 and H>3*t and N>=k
    X,Y,J,R=cyclic.data(r,h,t,n)
    assert X>=1 and Y>=1
    L=Identity()
    L.run(t+1,N-t,-1)
    if r==15 or h==0:
        L.point(t,-1);L.point(t+1)
    L.point(6*t+r//3)
    assert k<=6*t+r//3<=N
    Z=X+Y+t
    assert Z>=k
    for d in X,Y,Z:L.run(d,2*t+1)
    prev=-1
    for j in J:
        assert prev<j<=2*t
        prev=j
        l=j+t if j<=t else j-t-1
        assert 0<=l<=2*t
        x=X+j;y=Y+3*t-j-l
        for d in x,y,x+y:L.point(d,-1)
    for x,y in R:
        assert x>0 and y>0 and k<=x+y<=N
        for d in x,y,x+y:L.point(d)
    L.check()

def full_shift():
    check_endpoints();check_near()
    for r,h,n0 in [(9,0,3),(9,1,1),(15,0,2),(15,1,1)]:
        cyclic_case(r,h,n0)
    assert set(cyclic.small)=={45,51,81}
    for v,rows in cyclic.small.items():
        k=(5*v+19)//18-1
        H=v//2
        D=[v//3]
        for x,y in rows:
            z=min(x+y,v-x-y)
            assert z>=k
            D.extend((x,y,z))
        assert sorted(D)==list(range(1,H+1))

if __name__=='__main__':
    full_shift()
    print("Verified full shift families.")
