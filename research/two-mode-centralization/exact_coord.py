"""Exact: root coordinate y_v = (2R)^(-1/2), R = squared norm of the P0 part with root value 1.
T beats H in the single coordinate iff R_T<R_H.  n0>=3, n0+2<=n1<=63."""
from fractions import Fraction as Q
from exact_family import bracket
def RT(n0,n):
    q=n0-1;k=n-q
    a=bracket(lambda b:b*(n-3+b-(q-1)/(k+b))-1,Q(0),Q(1))
    return tuple(1+b*b+(q-1)*(b/(k+b))**2 for b in a)
def RH(n0,n):
    q=n0-1;a=bracket(lambda b:b*(n-1+q*b)-1,Q(0),Q(1))
    return tuple(1+q*b*b for b in a)
if __name__=="__main__":
    lose=[];c=0
    for n in range(5,64):
        for n0 in range(3,n-1):
            t,h=RT(n0,n),RH(n0,n);c+=1
            if t[1]<h[0]:continue
            assert t[0]>h[1];lose.append((n0,n))
    assert c==1770 and sorted(lose)==[(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(5,7),(6,8)]     # Theorem 3
    print("pairs",c,"T does not beat H in the coordinate exactly at",lose)
    for x in ((3,9),(14,18)): print(x,"y_T",float((2*RT(*x)[0])**Q(-1)) **.5,"y_H",float((2*RH(*x)[0])**Q(-1))**.5)
