"""Write finite full-information witnesses from the analytic formulas."""
from fractions import Fraction as Q
import json
import sys
from pathlib import Path


def witness(n, c):
    a = Q(2, 5)
    A = 1 - (1 - a)**n
    h = min(c, a)
    g = h + (1 - h/a)*A
    # Solve the birth/death Poisson equation starting at level zero.
    f = [Q(0)]
    step = Q(0)
    for j in range(n):
        step = (g - h - (1 - h/a)*(j > 0) + j*(1-a)/a*step)/(n-j)
        f.append(f[-1]+step)
    v = {f"{j},{w}": str(f[j]+h*w) for j in range(n+1) for w in (0,1)
         if w <= j and 1-w <= n-j}
    return dict(n=n, c=str(c), gain=str(g), bias=v, aggressive_rate=str(A/a-1))


if __name__ == "__main__":
    rows = [witness(n, Q(i,5)) for n in (2,3,10,30,100) for i in (1,2,3)]
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("full.json")
    out.write_text(json.dumps(rows,indent=2)+"\n")
