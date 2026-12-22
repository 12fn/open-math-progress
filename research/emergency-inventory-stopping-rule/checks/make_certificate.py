"""Construct bias witnesses from policies found numerically."""
from fractions import Fraction as Q
from math import lcm
import json

def solve(a):
    # Gaussian elimination, augmented system
    for j in range(len(a)):
        i = next(i for i in range(j,len(a)) if a[i][j])
        a[i],a[j] = a[j],a[i]
        p = a[j][j]
        a[j] = [x/p for x in a[j]]
        for i in range(j+1,len(a)):
            if a[i][j]:
                a[i] = [x-a[i][j]*y for x,y in zip(a[i],a[j])]
    z = []
    for r in reversed(a):
        z.insert(0,r[-1]-sum(x*y for x,y in zip(r[-1-len(z):-1],z)))
    return z

def make(s,S,t,T):
    H = 23
    # Off states first, then on states. One more unknown for cost.
    def on(i): return H+1+i-s-1
    n = on(H)+1
    a = [[Q(0)]*(n+2) for _ in range(n+1)]
    a[n][0] = Q(1) # normalize off(0)
    for i in range(H+1):
        a[i][n] = Q(1)
        a[i][-1] = Q(i) if i else Q(50)
        if i:
            a[i][i] += 1
            a[i][i-1] -= 1
        a[i][i] += Q(1,10)
        a[i][on(i if i>s else S)] -= Q(1,10)
        if i<=s: a[i][-1] += Q(4+S-i,10)
    for i in range(s+1,H+1):
        r = a[on(i)]
        r[n] = Q(1)
        r[-1] = Q(i)
        r[on(i)] += Q(11,10)
        r[on(S if i==s+1 else i-1)] -= 1
        if i==s+1: r[-1] += 4+S-s
        r[T if i<=t else i] -= Q(1,10)
        if i<=t: r[-1] += Q(29+8*(T-i),10)
    # For the seven upper bounds also supply integer stationary weights.
    if not s:
        b = [list(col[:-1])+[Q(0)] for col in zip(*a)][1:n]
        b.append([Q(1)]*(n+1))
        w0 = solve(b)
        m = lcm(*(x.denominator for x in w0))
        weights = [int(x*m) for x in w0[:T+1]+w0[H+1:H+T+1]]
    *v,g = solve(a)
    d = lcm(g.denominator,*(x.denominator for x in v))
    w = [int(d*(x-min(v))) for x in v]
    return dict(s=s,S=S,t=t,T=T,d=d,g=int(g*d),off=w[:H+1],on=[0]*(s+1)+w[H+1:],weights=weights if not s else [])

if __name__ == '__main__':
    rows = [make(s,S,7,14 if 3<=s==S-1 else 13)
            for S in range(1,7) for s in range(S)]
    rows.append(make(0,11,7,13))
    print(json.dumps(rows,indent=1))
