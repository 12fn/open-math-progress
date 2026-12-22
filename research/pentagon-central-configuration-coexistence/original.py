"""Direct outward interval checks in the notation of the UPC manuscript."""
from intervals import num
from itertools import combinations

def check(a,b,u,v):
    z,one = num(0),num(1)
    bodies = range(1,6)
    pt = [None,(z,a),(one,z),(-one,z),(one,-b),(-one,-b)]
    mass = [None,one,u,u,v,v]
    com = [sum(mass[i]*pt[i][l] for i in bodies)/sum(mass[1:]) for l in (0,1)]
    def diff(i,j,l):
        return pt[i][l]-pt[j][l]
    R = {}
    for i,j in combinations(bodies,2):
        distance = sum(diff(i,j,l).square() for l in (0,1)).sqrt()
        assert distance.l > 0
        R[i,j] = R[j,i] = (distance*distance*distance).recip()
    def acceleration(i,l):
        return sum(mass[j]*diff(j,i,l)*R[i,j] for j in bodies if i!=j)
    lam = -acceleration(2,0)
    assert lam.l>0
    components = [acceleration(i,l)+lam*(pt[i][l]-com[l]) for i in bodies for l in (0,1)]
    def area(i,j,k):
        return diff(i,j,0)*diff(i,k,1)-diff(i,j,1)*diff(i,k,0)
    pairs = {(i,j):sum(mass[k]*(R[i,k]-R[j,k])*area(i,j,k)
                       for k in bodies if k not in (i,j)) for i,j in combinations(bodies,2)}
    assert len(pairs)==len(components)==10
    for residuals in (components,pairs.values()):
        assert all(v.zero() and v.mag()<num('1e-16').l for v in residuals)
    # Two rows of (3) as printed, with determinant convention of (2).
    P,Q,H,U,W = [R[i,j] for i,j in [(1,2),(1,4),(2,3),(2,4),(2,5)]]
    A = area(2,3,4)
    bad34 = -(P-Q)*area(1,2,5)-u*(H-U)*A-v*(U-H)*A
    bad35 = -(P-Q)*area(1,2,4)-u*(H-W)*A+v*(W-H)*A
    assert bad34.l>0 and bad35.u<0
    assert (bad34+2*u*(H-U)*A).zero() and (bad35+2*u*(H-W)*A).zero()
    print('lambda',lam,'10 components and 10 pairs OK')
    print('printed (3) f34,f35',bad34,bad35)
