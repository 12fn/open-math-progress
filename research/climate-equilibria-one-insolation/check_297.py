"""Validate all free boundaries at Q=297 by a fixed point test."""
import sys
from bounds import (I,S,box,require,B,D,coast,modes,P,sun,ice,land,sea,
                    K,check_forcing)

R = S//10**10
def inverse(M):
    # Approximation only. Truncate all operations to the grid.
    n = len(M)
    a = [[(x.lo+x.hi)//2 for x in row]+[S*int(i==j) for j in range(n)]
         for i,row in enumerate(M)]
    for j in range(n):
        i = max(range(j,n),key=lambda i:abs(a[i][j]))
        a[j],a[i] = a[i],a[j]
        d = a[j][j]
        require(d!=0,'pivot')
        a[j] = [v*S//d for v in a[j]]
        for i in range(n):
            if i!=j:
                c = a[i][j]
                a[i] = [v-c*w//S for v,w in zip(a[i],a[j])]
    return [[I(v,v) for v in row[n:]] for row in a]

def test(f,J):
    A = inverse(J)
    cols = list(zip(*J))
    for i,row in enumerate(A):
        def dot(col):
            return sum(a*b for a,b in zip(row,col))
        def mag(v):
            return max(-v.lo,v.hi)
        m = sum(mag(int(i==j)-dot(col)) for j,col in enumerate(cols))
        require(S*mag(dot(f))+m*R < S*R,'fixed point test')

def system(warm,edges):
    # The last edge, if present, is the sole sea crossing.
    n = len(edges)
    z = edges[:-1]+[coast]+edges[-1:]
    k = max(n-1,0)
    f = [land if warm ^ bool(j%2) else ice for j in range(k+1)]
    if n==0:
        f.append(sea if warm else ice)
    elif n==1:
        f.extend([ice,sea])
    else:
        f.extend([sea,ice])
    require(z[0].lo>0 and z[-1].hi<box('.87').lo and
            all(a.hi<b.lo for a,b in zip(z,z[1:])),'ordering')
    basis = [modes(x) for x in z]
    part = [P(x,297) for x in z]
    u,v,d = [],[],[]
    for j,x in enumerate(z):
        e,de,h,dh = basis[j]
        p,dp = part[j]
        delta = f[j]-f[j+1]
        scale = delta*(1-x*x)/K
        u.append(scale*(p*dh-dp*h))
        v.append(scale*(p*de-dp*e))
        d.append(delta*297*sun(x)/(D*K))
    # Use the left zone at each join.
    temp,slope = [],[]
    for i,x in enumerate(z):
        e,de,h,dh = basis[i]
        p,dp = part[i]
        a,b = sum(u[i:]),sum(v[:i])
        temp.append(-203/B+f[i]*p+a*e+b*h)
        slope.append(f[i]*dp+a*de+b*dh)
    equator = -203/B+f[0]*P(box(0),297)[0]+sum(u)
    pole = -203/B+f[-1]*P(box(1),297)[0]+sum(v)
    ix = [i for i in range(len(z)) if i!=k]
    F = [temp[i]+(1 if i<k else 10) for i in ix]
    J = [[(slope[i] if i==j else 0)+
          d[j]*basis[min(i,j)][0]*basis[max(i,j)][2] for j in ix] for i in ix]
    return F,J,equator,temp[k],pole,sum(v),f

def validate(t,edges):
    warm = t.lo > -S
    require(all(x.lo==x.hi for x in edges),'grid centers')
    X = [I(x.lo-R,x.hi+R) for x in edges]
    F = system(warm,edges)[0]
    _,J,e,c,p,b,f = system(warm,X)
    test(F,J)
    require((e-t).lo > -S//10**6 and (e-t).hi < S//10**6,'temperature label')
    k = max(len(edges)-1,0)
    for y,level,frac in [(e,1,f[0]),(c,1,f[k]),(c,10,f[k+1]),(p,10,f[-1])]:
        require((y+level).hi<0 if frac is ice else (y+level).lo>0,'boundary status')
    if f[-1] is sea:
        require(b.hi<0,'concavity')
    z = [box(0)]+X[:-1]+[coast]+X[-1:]+[box(1)]
    def integral(x):
        return box('1.239')*x-box('.716')*x*x*x/3
    absorbed = sum(y*(integral(r)-integral(l)) for y,l,r in zip(f,z,z[1:]))
    return e,(297*absorbed-203)/B

def check(lines):
    check_forcing()
    last = None
    seen = set()
    means = []
    trends = {}
    print('row  equator (1e-6)  crossings  global mean (1e-5)')
    for i,line in enumerate(lines,1):
        t,*edges = map(box,line.split())
        e,mean = validate(t,edges)
        means.append(mean)
        unit = S//10**5
        label = (mean.lo+mean.hi+unit)//(2*unit)
        require(max(label*unit-mean.lo,mean.hi-label*unit)<unit,'mean label')
        whole,frac = divmod(abs(label),10**5)
        printed = ('-' if label<0 else '')+f'{whole}.{frac:05d}'
        require(last is None or last.hi<e.lo,'separation')
        last = e
        key = (e.lo>-S,len(edges))
        require(key not in seen,'repeated type')
        seen.add(key)
        # Optional comparisons for the evidence in CONJECTURES.md.
        hot,n = key
        if n>=6:
            m = n-1
            delta = (e+1) if hot else -(e+1)
            require(delta.lo*490>S and delta.hi*10<S,'search window')
            require(2*S < (m*m*delta).lo and 2*(m*m*delta).hi<5*S,'scaled amplitude')
            r = I(edges[-1].lo-R,edges[-1].hi+R)
            require(r.lo>59*S//100 and r.hi<64*S//100,'sea window')
            end_warm = hot ^ bool(m%2)
            trends.setdefault((hot,end_warm),[]).append((m,r,mean,delta))
        print(i,line.split()[0],2*len(edges),printed)
    expected = {(False,n) for n in range(24)} | {(True,n) for n in [0,*range(2,25)]}
    require(seen==expected,'missing types')
    for (_,end_warm),group in trends.items():
        group.sort(key=lambda x:x[0])
        for a,b in zip(group,group[1:]):
            require(a[3].lo>b[3].hi,'amplitude trend')
            for j in [1,2]:
                require(a[j].lo>b[j].hi if end_warm else a[j].hi<b[j].lo,'parity trend')
    means.sort(key=lambda y:y.lo)
    require(all(b.lo-a.hi>S//2000 for a,b in zip(means,means[1:])),'mean gap')
    print('PASS: 48 separated profiles at Q=297, mean gaps > 0.0005')

if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'profiles.txt') as f:
        check(f)
