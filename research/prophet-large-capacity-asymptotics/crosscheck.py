"""Independent small integer recursion, with explicit state coordinates."""
from certify import run, Q, U, COST
from kernel import data, weights
from fractions import Fraction as F
from math import ceil


def slow(M,d,J,rate,delayed):
    # Distances measured in half-cells of destination lattice.
    masses = {2*i-h:w for h in (0,1)
              for i,w in enumerate(weights(d,h),-10*d+h)}
    R = 13*M*d
    sites = range(-R,R+1)
    units = [2**j*M for j in range(J,-1,-1)
             for _ in range(M*M if j==J else 3*M*M//4)]
    values = [max(0,i)*U//(units[-1]*d) for i in sites]
    for step in range(len(units)-1,-1,-1):
        prev = units[max(0,step-1)]
        cur = units[step]
        fee = F(rate, COST*(prev if delayed else cur)**2)
        next_values = []
        for i in sites:
            center = 2*i*cur//prev
            total = sum(masses.get(2*j-center,0)*v for j,v in zip(sites,values))
            next_values.append(max(0,total//Q-ceil(fee*U)))
        values = next_values
    return [values[R],next((i for i,v in zip(sites,values) if v),R+1)]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without Python optimization')
    for M,d,J,c in [(4,2,0,1),(4,2,2,70000000),(4,3,2,99999999),
                    (6,2,2,45000000),(4,4,1,63000000)]:
        for delayed in (0,1):
            a = run(M,d,J,c,delayed,data(d))
            b = slow(M,d,J,c,delayed)
            assert a == b, (M,d,J,c,delayed,a,b)
    print('10 integer grid cross-checks passed')
