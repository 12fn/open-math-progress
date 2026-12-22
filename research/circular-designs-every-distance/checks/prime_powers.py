"""Local tests for prime-power-orders.md. Python 3 standard library.

These are examples of the identities and inequalities used there. The proof is on paper.
"""
from fractions import Fraction
from math import log

from three_distances import plus, times, require


# A local 4-distance test over a 3-dimensional space over F9.
# Directions in each 8-position interval are 8 distinct subfield scalars.
def add(x, y):
    return tuple(plus(a, b, 3) for a, b in zip(x, y))


def scale(c, v):
    return tuple(times(c, a, 3) for a in v)


def H(i, z):
    return add(z[:3], scale(i, z[3:]))


def local_test():
    zero = (0,)*6
    x = zero
    y = (1,0,0,0,0,0)
    z = (2,0,0,0,0,0)
    u = (0,1,0,0,0,0)
    v = (0,0,1,0,0,0)
    # A_w=(w,u,v). Apply A_y^-1, A_z, A_x^-1, A_y.
    steps = []
    for w, left, right in [(y,v,u),(z,u,v),(x,v,u),(y,u,v)]:
        support = []
        shifts = []
        for which, end in enumerate([left, right]):
            a = add(end, scale(2, w))
            basis = [a]
            for h in ([1,3] if which == 0 else [0,2]):
                D = [(i+h)%9 for i in range(8)]
                for i in range(4):
                    for j in range(4, i+5):
                        r, s = D[i], D[j]
                        diff = plus(s, times(2,r,3), 3)
                        inv = next(b for b in range(9) if times(diff,b,3)==1)
                        dy = scale(inv,H(s,a))
                        dx = scale(times(2,r,3),dy)
                        basis.append(dx+dy)
            W = {zero}
            for b in basis:
                W = {add(h, scale(c,b)) for c in range(3) for h in W}
            support.append({add(w,h) for h in W})
            shifts.append(a)
        require(support[0] & support[1] == {w}, "support overlap")
        for h in range(4):
            index = (h+1)%2
            shift = scale(2 if h < 2 else 1, shifts[index])
            P = {b:add(b,shift) for b in support[index]}
            require(set(P)==set(P.values()), "boundary permutation")
            D = [(i+h)%9 for i in range(8)]
            for i in range(4):
                for j in range(4,i+5):
                    old = {(H(D[i],b),H(D[j],b)) for b in P}
                    new = {(H(D[i],b),H(D[j],P[b])) for b in P}
                    require(old==new and len(old)==len(P), "projection")
            steps.append(P)
    all_nodes = set().union(*steps)
    for node in all_nodes:
        out = node
        for perm in steps:
            out = perm.get(out,out)
        require(out == {x:y,y:z,z:x}.get(node,node), "3-cycle")
    print("k=4 local check:",len(all_nodes),"states touched, 160 projections and routing passed")


def counter_test(p, d):
    q = p**d
    eta = next(a for a in range(1,p) if len({pow(a,i,p) for i in range(p-1)})==p-1)
    L = q*q//p
    fixed = pow(1-eta,-1,p)
    # Check both orbit labels, including the angular shift along the shorter cycle.
    lengths = []
    for first in [fixed, 0]:
        j,h = 0,first
        length = 0
        while True:
            require((h==pow(eta,j,p)*fixed%p) == (first==fixed), "wrong orbit")
            h = (eta*h + (j==L-1))%p
            j = (j+1)%L
            length+=1
            if (j,h)==(0,first):
                break
        lengths.append(length)
    require(lengths==[L,(p-1)*L], "wrong lengths")
    for b in range(q):
        h = b//(q//p)
        short = sum(h==pow(eta,j,p)*fixed%p for j in range((b*q)%L,(b*q)%L+q))
        require(q-short>=q//(p-1) and (not h or short>=q//(p-1)), "slope count")


def inequalities():
    """Section 4 at 108 parameter choices, including d = 100(k+1)^2 exactly."""
    count = 0
    for k in range(1, 7):
        for p in (3, 5, 7, 11, 101, 1009):
            for d in (100*(k+1)**2, 100*(k+1)**2+1, 200*(k+1)**2):
                B, q = p**(1+k*(k+1)), p**d
                J = 10**6*k*d**3*p**3*B*B
                E = 2*J-1
                R = (1+64*B*B)*(1+2*d*log(p))
                layers = 2*d*((p-1)//2) + (d*d+7*d)*p*p + d*((p-1)//2) + 1
                require(R+1 <= 260*d*p*B*B, "rounds")
                require(layers <= 20*d*d*p*p, "layers")
                require(2*k*(1+20*d*d*p*p*16*260*d*p*B*B) <= J, "length")
                require(J**3 <= q and 2*J < q-1 and k < q-2, "size of J")
                require(Fraction(7, q*q) + Fraction(4*(B*B+2*B*E), q) < 1, "union bound")
                require(1+E < q//(p-1), "slopes")
                count += 1
    print("Inequalities of section 4 hold at", count, "parameter choices")


if __name__ == "__main__":
    local_test()
    for pair in [(3,2),(3,4),(5,2),(5,3),(7,2),(11,2)]:
        counter_test(*pair)
    print("Two-orbit counters passed at four primes")
    inequalities()
