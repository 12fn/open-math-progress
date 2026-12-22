"""Run with python3 proof.py, with assertions enabled."""
from original import check
from intervals import I, S, num, show
from fractions import Fraction
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Do not disable assertions")

H = num('0.125')
center = list(map(num, ('1.57033348793408098560','0.88011180423551812079',
                        '0.47538350138205428173','0.95717653145395052342')))

def box(radius):
    w = num(radius).u
    return [c+I(-w,w) for c in center]

def invcube(s):
    return (s*s.sqrt()).recip()

def data(x,h):
    p = invcube(1+(x-h).square())
    q = invcube(1+(x+h).square())
    D = H-invcube(4+4*h.square())
    r = H*(h.square().recip()-h)/D
    return p,q,D,r

def values(x,h,p,q,D,r):
    g = (x-r)*(x-h)*(p-H)+(x+r)*((x+h)*(q-H)+(x-r)*D)
    return g, (p-q)/(2*D), r

def derivatives(x,h):
    p,q,D,r = data(x,h)
    g,d,r = values(x,h,p,q,D,r)
    dg,dd,dr = [],[],[]
    for X,B in [(1,0),(0,1)]:
        P = -3*p*(x-h)*(X-B)/(1+(x-h).square())
        Q = -3*q*(x+h)*(X+B)/(1+(x+h).square())
        L = 3*(H-D)*h*B/(1+h.square())
        R = (H*(-2*(h*h.square()).recip()-1)*B-r*L)/D
        dr.append(R)
        dd.append(((P-Q)/2-d*L)/D)
        dg.append(((X-R)*(x-h)+(x-r)*(X-B))*(p-H)+(x-r)*(x-h)*P
                  + ((X+R)*(x+h)+(x+r)*(X+B))*(q-H)+(x+r)*(x+h)*Q
                  + 2*(x*X-r*R)*D+(x.square()-r.square())*L)
    return g,d,r,dg,dd,dr

def system(B):
    x,h,y,k = B
    g,d,r,G,A,R = derivatives(x,h)
    f,e,s,F,C,T = derivatives(y,k)
    z = num(0)
    return [g,f,d-e,r*y-s*x], [G+[z,z],[z,z]+F,A+[-c for c in C],
                                    [R[0]*y-s,R[1]*y,r-T[0]*x,-T[1]*x]]

def inverse(J):
    # Rational Gaussian elimination to choose the preconditioner.
    M = [[Fraction(v.l+v.u,2*S) for v in row]+[int(i==j) for j in range(4)]
         for i,row in enumerate(J)]
    for j in range(4):
        p = next(i for i in range(j,4) if M[i][j])
        M[p],M[j] = M[j],M[p]
        a = M[j][j]
        M[j] = [v/a for v in M[j]]
        for i in range(4):
            if i!=j:
                M[i] = [v-M[i][j]*w for v,w in zip(M[i],M[j])]
    return [[num(Fraction(round(v*10**16),10**16)) for v in row[4:]] for row in M]

def local():
    f,J = system(center)
    C = inverse(J)
    print('C rows')
    for row in C:
        assert all(v.l==v.u for v in row)
        print(*[show(v.l) for v in row])
    err = max(sum(a*b for a,b in zip(row,f)).mag() for row in C)
    print('offset <=',show(err))
    for radius in ('1e-20','1e-4'):
        _,J = system(box(radius))
        norm = max(sum((int(i==j)-sum(a*b for a,b in zip(row,col))).mag()
                       for j,col in enumerate(zip(*J))) for i,row in enumerate(C))
        print('radius',radius,'norm <=',show(norm),'image radius <=',
              show(err+(norm*num(radius).u+S-1)//S))
        assert err*S+norm*num(radius).u < S*num(radius).l
    x,h,y,k = box('1e-20')
    assert x.l>h.u and 0<y.l<y.u<k.l
    assert h.u<S and k.u<S
    for X,B in [(x,h),(y,k)]:
        g,d,r = values(X,B,*data(X,B))
        total = d*X/r
        u,v = (total-d)/2, (total+d)/2
        assert 0<r.l and r.u<X.l and 0<u.l and u.u<v.l
        assert (u-num('2.10330525262437355')).mag()<num('1e-17').l
        assert (v-num('5.59376648042346548')).mag()<num('1e-17').l
        print('a,b,u,v',X-B,2*B,u,v)
        check(X-B,2*B,u,v)

@lru_cache(8192)
def screen(l,u,b,t):
    x,h = I(l,u),I(b,t)
    p,q,D,r = data(x,h)
    if r.l >= u:
        return None
    g,d,r = values(x,h,p,q,D,r)
    if not g.zero():
        return None
    return d,r

def exhaust():
    region = box('1e-4')
    count = Counter()
    def visit(B,n):
        x,h,y,k = B
        if x.u<h.l or y.l>k.u:
            count['geometry']+=1
            return
        a = screen(x.l,x.u,h.l,h.u)
        b = screen(y.l,y.u,k.l,k.u)
        if a is None or b is None:
            count['single']+=1
            return
        d,r = a
        e,s = b
        if d.l>e.u or e.l>d.u:
            count['difference']+=1
            return
        if not (r*y-s*x).zero():
            count['ratio']+=1
            return
        if all(c.l<=v.l and v.u<=c.u for v,c in zip(B,region)):
            count['local']+=1
            return
        assert n<120, B
        j = max(range(4),key=lambda i:B[i].u-B[i].l)
        for half in B[j].split():
            visit(B[:j]+[half]+B[j+1:],n+1)
    visit([I(S//2,3*S),I(S//2,S),I(0,S),I(S//2,S)],0)
    print('leaves:',sum(count.values()),count)

if __name__ == '__main__':
    local()
    exhaust()
