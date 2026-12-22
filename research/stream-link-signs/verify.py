"""Python 3, standard library. No imports from probe, generator or CAS."""
import json
import sys
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path

def require(test, reason):
    if not test:
        raise ValueError(reason)

N = range(4)
def matrix(entry):
    return [[entry(i,j) for j in N] for i in N]

def det(A):
    total = 0
    for p in permutations(N):
        prod = (-1)**sum(p[i] > p[j] for i in N for j in range(i+1,4))
        for i in N:
            prod *= A[i][p[i]]
        total += prod
    return total

def value(p, x):
    y = 0
    for a in p:
        y = y*x + a
    return y

def sturm(p):
    p = list(map(Q,p))
    seq = [p, [a*(4-i) for i,a in enumerate(p[:-1])]]
    while len(seq[-1]) > 1:
        t,b = seq[-2][:],seq[-1]
        while len(t) >= len(b):
            c = t[0]/b[0]
            for i,a in enumerate(b):
                t[i] -= a*c
            while t and not t[0]:
                t.pop(0)
        require(t, "nonsimple")
        seq.append([-z for z in t])
    def variations(x):
        signs = [y>0 for y in (value(f,x) for f in seq) if y]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return variations

def verify(c):
    require(set(c)==set('L u r adjoint directed symmetric growth polynomials intervals barriers merged'.split()),'schema')
    def vector(key):
        v = c[key]
        require(len(v)==4 and all(type(x)==str for x in v),key)
        return list(map(Q,v))
    L = matrix(lambda i,j: 0)
    levels = [0,0,1,1]
    for a,b in [(0,2),(0,3),(1,3)]:
        require(levels[b]==levels[a]+1,'level')
        for i,j,t in [(b,a,4),(a,b,3)]:
            L[i][j] += t
            L[j][j] -= t
    for j in N:
        seen = {j}
        for _ in range(3):
            seen |= {i for i in N for a in seen if L[i][a]>0}
        require(len(seen)==4 and sum(row[j] for row in L)==0,'stream')
    require(c['L']==L,'L')
    u,r,v = map(vector,['u','r','adjoint'])
    require([1000*x for x in u]==[868,965,1091,1185] and u[3]>u[2]>1,'sinks')
    require(0<min(r) and max(r)<10 and r[2]>r[3],'rates')
    for i in N:
        require(sum(L[i][j]*u[j] for j in N)+r[i]*u[i]*(1-u[i])==0,'equilibrium')
    J = matrix(lambda i,j: L[i][j]+(i==j)*r[i]*(1-2*u[i]))
    require(det(J)!=0,'singular')
    for j in N:
        require(sum(J[i][j]*v[i] for i in N)==-1,'adjoint')
    for key,links in [('directed',[(2,3)]),('symmetric',[(2,3),(3,2)])]:
        D = sum(u[a]*(v[b]-v[a]) for a,b in links)
        require(D==Q(c[key]) and (D<0 if key=='directed' else D>0),key)

    # Limiting symmetric equilibrium. The last residual sums the bottom rows.
    lo,hi = c['merged']
    require(len(lo)==len(hi)==3 and all(type(n)==int for n in lo+hi),'merged box')
    require(all(500<a<b for a,b in zip(lo,hi)),'merged order')
    ends = []
    for z,sign in [(lo,1),(hi,-1)]:
        x,y,s = [Q(a,1000) for a in z]
        w = [x,y,s,s]
        H = [r[i]*(2*w[i]-1)-L[i][i] for i in N]
        ends.append(H)
        f = [sum(L[i][j]*w[j] for j in N)+r[i]*w[i]*(1-w[i]) for i in N]
        require(all(t*sign>0 for t in (f[0],f[1],f[2]+f[3])),'merged residual')
    a,b = ends
    low3 = a[3]-24/a[0]-12/a[1]
    high2 = b[2]-24/b[0]
    require(low3>0 and high2>0 and
            (1+3/b[0])*low3 > (1+3/a[0]+3/a[1])*high2,'limit sign')
    # For each line u+k*z/10^5, F/k is affine. Bound using exact endpoints.
    require(len(c['barriers'])==2,'barriers')
    for mode,(low,high) in enumerate(c['barriers']):
        require(len(low)==len(high)==4 and all(type(n)==int for n in low+high),'vectors')
        require(all(a<=b for a,b in zip(low,high)),'ordered')
        require(sum(low)>0 if mode else sum(high)<0,'mass')
        for z,sign in [(low,1),(high,-1)]:
            t = [Q(a,100000) for a in z]
            for k in [Q(0),Q(1,1000)]:
                y = [a+k*b for a,b in zip(u,t)]
                require(0<min(y) and max(y)<=2,'box')
                flux = y[2]-mode*y[3]
                for i,b in enumerate([0,0,-1,1]):
                    residual = sum(J[i][j]*t[j] for j in N)-k*r[i]*t[i]**2+b*flux
                    require(sign*residual>=0,'barrier')
    g = c['growth']
    require(g==[5,4,1,1] and g[0]>g[1] and g[2]==g[3],'growth')
    require(len(c['polynomials'])==len(c['intervals'])==2,'cases')
    tops = []
    for k in [0,1]:
        p = c['polynomials'][k]
        require(len(p)==5 and p[0]==1 and all(type(z)==int for z in p),'monic')
        for x in range(5):  # identity of polynomials of degree at most four
            A = matrix(lambda i,j: (x-g[i])*(i==j)-L[i][j]+k*(j==0)*((i==0)-(i==1)))
            require(det(A)==value(p,x),'determinant')
        V = sturm(p)
        intervals = c['intervals'][k]
        require(len(intervals)==4,'root count')
        last = None
        for pair in intervals:
            a,b = map(Q,pair)
            require(a<b and (last is None or last<a),'disjoint')
            require(value(p,a)*value(p,b)<0 and V(a)-V(b)==1,'isolation')
            last = b
        require(Q(282+4*k,100)<a and b<Q(283+4*k,100),'Lean bracket')
        tops.append((a,b))
    a,b = tops[0]
    require(b < tops[1][0] and 2<a<b<3,'increase')
    # Upper bound for x^3+7x^2-14x-48 throughout old top interval
    require(b**3+7*b**2-14*a-48<0,'initial slope')
    return tops

if __name__=='__main__':
    file = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    try:
        tops = verify(json.loads(file.read_text()))
    except (ValueError, KeyError, IndexError, ZeroDivisionError, TypeError) as e:
        sys.exit('REJECT '+str(e))
    print('PASS  M\' directed < 0 < M\' symmetric. Growth increases. Top brackets',tops)
