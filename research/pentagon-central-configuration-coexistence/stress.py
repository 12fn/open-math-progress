"""Independent numerical stress test only. No imports from the proof."""
from decimal import Decimal as N, getcontext
from itertools import combinations, product

getcontext().prec = 60
one = N(1)
zero = N(0)

def raw(a,b,u,v):
    points = [(zero,a),(one,zero),(-one,zero),(one,-b),(-one,-b)]
    masses = [one,u,u,v,v]
    acc = [[zero,zero] for _ in points]
    for i,j in combinations(range(5),2):
        diff = [points[j][l]-points[i][l] for l in range(2)]
        length = sum(t*t for t in diff).sqrt()
        for l in range(2):
            term = diff[l]/length**3
            acc[i][l] += masses[j]*term
            acc[j][l] -= masses[i]*term
    com = [sum(m*q[l] for m,q in zip(masses,points))/sum(masses) for l in range(2)]
    lam = -acc[1][0]
    assert lam > 0
    return [f[l]+lam*(q[l]-com[l]) for f,q in zip(acc,points) for l in range(2)]

def both(z):
    a,b,c,d,u,v = z
    return raw(a,b,u,v)+raw(c,d,u,v)

def sub(z):
    return [bothval for j,bothval in enumerate(both(z)) if j%10 in (1,6,7)]

def step(z):
    e = N('1e-22')
    def shifted(j,s):
        return sub([x+s*e*(i==j) for i,x in enumerate(z)])
    cols = [[(a-b)/(2*e) for a,b in zip(shifted(j,1),shifted(j,-1))] for j in range(6)]
    m = [list(row) for row in zip(*cols,sub(z))]
    for i in range(6):
        j = max(range(i,6), key=lambda t: abs(m[t][i]))
        m[i],m[j] = m[j],m[i]
        m[i] = [x/m[i][i] for x in m[i]]
        for j in range(6):
            if j!=i:
                m[j] = [a-m[j][i]*b for a,b in zip(m[j],m[i])]
    return [a-row[-1] for a,row in zip(z,m)]

start = list(map(N,'0.6902215350 1.760223592 -0.4817929224 1.914353033 2.103305 5.593767'.split()))
print('printed data, max discrepancy',max(map(abs,both(start))))
z = start
for _ in range(4):
    z = step(z)
print('direct Newton', *z, sep='\n')
print('max over 20 components',max(map(abs,both(z))))
assert max(map(abs,both(z))) < N('1e-45')
a,b,c,d,u,v = z
print('x,h,y,k',a+b/2,b/2,c+d/2,d/2)
# Evaluate all 20 components at every vertex of a tiny 6-dimensional cube.
offset = N('1e-9')
errors = [max(map(abs,both([x+offset*t for x,t in zip(z,signs)])))
          for signs in product([-1,1],repeat=6)]
print('minimum max discrepancy at 64 perturbed vertices',min(errors))
assert min(errors)>N('1e-12')
def size(*q):
    return max(map(abs,raw(*q)))
assert size(-1*one,2*one,u,u)<N('1e-50')  # centered square control
assert size(-1*one,2*one,u,v)>N('.01')
assert size(-d-c,d,v,u)<N('1e-45')  # reflected and relabelled
for name,args in [('flipped apex only',(-d-c,d,u,v)),('swapped rows only',(c,d,v,u)),
                  ('edge',(zero,d,u,v)),('slender',(a,N('.01'),u,v))]:
    print(name,size(*args))
    assert size(*args)>N('1e-3')
