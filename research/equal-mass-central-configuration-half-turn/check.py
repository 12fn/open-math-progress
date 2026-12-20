"""Standalone verifier. Only Python integer arithmetic. See proof.md, verification A."""
import json
import sys

S = 10**40
N = 14
I = range(N)

def require(test, message):
    if not test:
        raise ValueError(message)

def vector(v):
    return type(v) is list and len(v) == N and all(type(x) is int for x in v)

def verify(data):
    require(set(data) == {'center', 'recip', 'inverse'}, 'format')
    p, t, b = (data[k] for k in ('center', 'recip', 'inverse'))
    require(vector(p) and all(type(a) is list and len(a) == n and all(map(vector,a))
                              for n,a in [(7,t),(14,b)]), 'shape')
    require(max(map(abs,p)) <= 3*S and p[1] == 0 and
            min(p[0],p[2],p[3]) > S//2, 'frame')
    radii2 = [p[i]**2+p[i+1]**2 for i in range(0,N,2)]
    require(min(radii2) > S*S//10, 'origin')
    require(all(abs(r-s) > S*S//100 for i,r in enumerate(radii2)
                for s in radii2[:i]), 'pair radii')
    require(max(abs(x) for row in b for x in row) <= 3*S, 'inverse bound')

    # f has denominator S^4 and J has denominator S^7.
    f = []
    jac = []
    for i in I:
        a, u = divmod(i,2)
        v = p[i] * S**3 * (1+(i==1))
        row = [int(i==h) * (1+(i==1)) * S**7 for h in I]
        for j in I:
            sign = 1 if j<7 else -1
            c = j%7
            w = t[a][j]
            if j == a:
                require(w == 0, 'diagonal')
                continue
            d = [p[2*a+k]-sign*p[2*c+k] for k in range(2)]
            q = sum(x*x for x in d)
            require(q >= S**2//2 and 0<w<=2*S and
                    abs(q*w*w-S**4)*10**34 <= S**4, 'reciprocal')
            v -= d[u]*w**3
            for h in I:
                k = h%2
                dz = (h//2==a) - sign*(h//2==c)
                row[h] -= dz*((k==u)*w**3*S**4 - 3*d[k]*d[u]*w**5)
        f.append(v)
        jac.append(row)
    require(max(map(abs,f))*10**34 <= S**4, 'residual')
    for i in I:
        for j in I:
            r = sum(b[i][k]*jac[k][j] for k in I) - (i==j)*S**8
            require(abs(r)*10**6 <= S**8, 'inverse defect')
    print('A PASS. Integer witness satisfies the bounds in proof.md.')

if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'witness.json') as stream:
        verify(json.load(stream))
