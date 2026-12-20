"""Propose an interval using floating decimal log weights and the binomial recursion.
The certified verification is in verify_interval.py. No decimal fact is assumed.
"""
import json
from decimal import Decimal as D, localcontext


def propose():
    with localcontext() as ctx:
        ctx.prec = 65
        n = 4096
        N = D(n)
        root = N.sqrt()
        r = (1-1/(2*root))/root
        p = r*r/(1+r*r)
        # Descend from n by multiplying inverse ratios.
        inv = [D(0),D(1)]
        for i in range(2,n+1):
            inv.append(1/(1+(i-1)*inv[-1]))
        log_count = -sum(x.ln() for x in inv[1:])
        f = (N.ln()-1)/N + 2/(N*root) + (D(1)/2-D(2).ln())/N**2
        f -= 5/(12*N**2*root)
        f += 17/(48*N**3)
        baseline = 2*log_count + N*(1+r*r).ln()
        mass = (1-p)**n
        g = D(1)
        a = b = D(0)
        for k in range(81):
            a += mass*g.ln()
            b += mass*g*g
            mass *= (n-k)*p/((k+1)*(1-p))
            g *= inv[n-k]/r
        low = N*(baseline+2*a-N**2*f)
        high = N*(baseline+b.ln()-N**2*f)
        return {'N': n,'r': '127/8192','scale':10**6,
                'lower':int(low*10**6),'upper':int(high*10**6)+1}


if __name__ == '__main__':
    print(json.dumps(propose(), indent=2))
