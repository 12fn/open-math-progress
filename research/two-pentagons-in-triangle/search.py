"""Optional numerical exploration only. Neither verifier uses this code.
Try wall/separator orientations on an angle grid and estimate feasible
weights for the chosen partitions. Angles in degrees.
"""
from itertools import product
from math import ceil
from math import radians, sin, cos
def c(x): return cos(radians(x))
def s(x): return sin(radians(x))
def h(v,x): return c((v-x)%72-36)
def calc(a,i,j):
    A=[36,12,60,24-a][i]
    B=[36,12,60-a][j]
    u=24-a
    k=s(60+a)
    C=sum(h(v,A) for v in [36,12,60])
    L=(s(a)*h(12,A)+k*h(60,A)+s(60)*h(u,A))/k
    R=(k*h(36,B)+s(60-a)*h(12,B)+s(60)*h(u+36,B))/k
    return (1+(C-L)/R)/C*2*s(60)*s(36), C,L,R
T=s(24)/s(84)
r0=calc(0,3,0)[3]
rT=calc(24,3,0)[3]
M=calc(24,3,0)[0]/(2*s(60)*s(36))
K=M*r0
def r(t): return r0 + t*(rT-r0)/T if t<=T else rT+(.55*r0-rT)*(t-T)/(1-T)
def vals(P,o,z,t):
    # orientations o..o+24; vertices numbered o+36+72i
    def f(v):
        return (1-z)*c(v-o-36)+z*c(v-o-60)
    def h(w): return max(f(w-72*i) for i in range(5))
    d=(1-2*(1-c(24))*z*(1-z))**.5
    if z!=.5: d=ceil(d*10000)/10000
    if P=='A':
        base=t*h(300)+h(60)-r0+(K-d)*r(t)
        return [base-f(60-72*i)-t*f(300-72*i) for i in range(5)]
    base=h(180)+(1-t)*h(300)-d*r(t)
    return [base-f(180-72*i)-(1-t)*f(300-72*i) for i in range(5)]

def weights(corners):
    for i in range(5):
        if all(row[i] >= -1e-10 for row in corners):
            return i,i,[100]
    for i in range(5):
        for j in range(i+1,5):
            good = [m for m in range(1,100) if all(
                m*row[i]+(100-m)*row[j] >= -1e-9 for row in corners)]
            if good:
                return i,j,good
    raise ValueError('refine partition')


if __name__ == '__main__':
    print('Trial objective and angle by orientation choices')
    for i,j in product(range(4),range(3)):
        print(i,j,max((calc(n/100,i,j)[0],n/100) for n in range(6001)))
    splits = {('A',2,'L'):[0,4,5,6,7,8], ('A',2,'H'):[0,2,4,8],
              ('B',0,'H'):[0,4,8], ('B',1,'L'):[0,2,4,8]}
    print('Role, sector, interval, ends, vertices, estimated weight range')
    for key in product('AB', range(3), 'LH'):
        role,sector,zone = key
        interval = (0,T) if zone=='L' else (T,1)
        ends = splits.get(key,[0,8])
        for l,u in zip(ends,ends[1:]):
            i,j,good = weights([vals(role,12+24*sector,n/8,t)
                                for n,t in product([l,u],interval)])
            print(*key,l,u,i,j,min(good),max(good))
