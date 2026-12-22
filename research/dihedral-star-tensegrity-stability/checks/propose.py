"""Untrusted floating-point generator. Outputs candidate intervals to stdout."""
from math import pi, sin, sqrt, gcd, floor
import json

out = {}
for n in range(3, 11):
    def squared(k):
        return sin(pi*k/n)**2
    roots = [round(10**12*squared(k)) for k in range(1, (n+1)//2)]
    peak = squared(n//2)
    limits = {}
    for v in range(1, n//2+1):
        if gcd(v,n) == 1:
            a = squared(v)
            x = (sqrt(1 + peak*(peak/a-1)) - 1)/peak
            limits[str(v)] = floor(10**6*sqrt((1-a)*x))
    out[str(n)] = [roots, limits]
print(json.dumps(out, indent=2))
