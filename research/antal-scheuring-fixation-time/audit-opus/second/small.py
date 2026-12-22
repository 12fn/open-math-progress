"""Integer coefficient certificate for AS conjecture 2 at N=3,...,14.
See first-and-second.md for why only these cones and coefficients are needed.
Keys encode exponent vectors in base n+1; total degree never exceeds n.
"""
from math import lcm

def plus(*terms):
    out = {}
    for p in terms:
        for k,v in p.items():
            out[k] = out.get(k,0)+v
    return {k:v for k,v in out.items() if v}

def scale(p,a):
    return {k:v*a for k,v in p.items() if v*a}

def mul(p,q):
    out = {}
    for i,u in p.items():
        for j,v in q.items():
            out[i+j] = out.get(i+j,0)+u*v
    return {k:v for k,v in out.items() if v}

def check(n,m):
    h = lcm(*range(1,n+1))
    X = [(n+1)**i for i in range(n+1)]
    # Interior z + ramps with vertices up to (resp. from) m.
    q = [{}]
    for i in range(1,n):
        row = {X[0]:1}
        for j in range(i+1,m+1):
            row[X[j-1]] = j-i
        for j in range(m,i):
            row[X[j]] = i-j
        q.append(row)
    L = plus(scale(q[1],2),scale(q[2] if m>1 else q[1],-1))
    R = plus(scale(q[n-1],2),scale(q[n-2] if m<n-1 else q[n-1],-1))
    S = plus(*q)
    # Average two lower bounds, or use just the strict one.
    a = int(m>1 and (n,m)!=(13,2))
    b = int(m<n-1)
    q[0] = plus(scale(plus(S,R),2-a),scale(L,n*a),{X[n-1]:1})
    q.append(plus(scale(plus(S,L),2-b),scale(R,n*b),{X[n]:1}))
    for i in range(1,n):
        q[i] = scale(q[i],2*n)
    # Accumulate a sum of fractions E_j/q_j without any division.
    P,G = {0:1},{}
    for j in range(1,n):
        S,U = plus(*q[:j]),plus(*q[j+1:])
        E = plus(scale(mul(S,plus(U,scale(q[j],j-n))),h//(n+1-j)),
                 scale(mul(U,plus(S,scale(q[j],-j))),h//(j+1)))
        G = plus(mul(G,q[j]),mul(E,P))
        P = mul(P,q[j])
    low = min(G.values())
    hit = G.get((n-1)*X[0]+X[n-1],0)
    if low<=0 or hit<=0:
        raise ArithmeticError((n,m,low,hit))
    print(n+1,m,a,b,len(G),low,hit,flush=True)

if __name__=='__main__':
    print('N m a b nonzero min_nonzero coeff(z^(n-1)*u)')
    for n in range(2,14):
        for m in range(1,n//2+1):
            check(n,m)
    print('PASS')
