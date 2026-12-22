"""Exact rational query, using invariants in proof.md. Pass k, s and L (squared)."""
from fractions import Fraction as Q
import sys

def classify(k,s,L):
    s,L=Q(s),Q(L)
    if k not in (1,2) or not (0<s<=Q(1,3) and 0<L<27):
        raise ValueError('need k=1 or 2, 0<s<=1/3, 0<L<27')
    a=k*s
    b=-1-(2*k-1)*s
    c=L*(1-k*s)
    d=L*((4*k-1)*s-4)
    e=L*(4-(4*k-2)*s)
    I=12*a*e-3*b*d+c*c
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc=4*I**3-J**2
    if disc>0:
        return (1,1,1)
    if disc<0:
        return (1,)
    # A triple root has I=0. For one double root plus two
    # different simple roots, I is nonzero (translate to the double root).
    return (3,) if I==0 else (1,2)

if __name__=='__main__':
    k,s,L=sys.argv[1:]
    print('Exterior multiplicities, sorted by size:', classify(int(k),s,L))
