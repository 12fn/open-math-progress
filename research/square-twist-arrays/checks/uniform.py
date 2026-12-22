"""Finite subarrays of the constant-chirality pattern cut along box edges."""
from fractions import Fraction as F
from exact import add,rot,Arrangement
from arrays import quad

def uniform(n,m,s,k=1):
    s,k=F(s),F(k)
    a,b=(k+1)/2,(1-k)/2
    d=s+2
    def center(i,j):
        return (i*d+j*k,j*d-i*k)
    faces={}
    def horizontal(i,j,r):
        o=center(i,j)
        v=rot if r else (lambda p:p)
        return quad([add(o,v(p)) for p in
                     [(a,b),(b,-a),(d-b,b),(d-a,-a)]])
    for i in range(-1,n):
        for j in range(-1,m):
            o=center(i,j)
            faces['Q',i,j]=quad([add(o,(x,y)) for x in (a,d-b) for y in (b,d-a)])
            if j>=0:
                faces['H',i,j]=horizontal(i,j,0)
            if i>=0:
                faces['V',i,j]=horizontal(i,j,1)
            if i>=0 and j>=0:
                faces['D',i,j]=quad([add(o,p) for p in
                                     [(a,b),(-b,a),(-a,-b),(b,-a)]])
    # Positive for H(i,j) means above the southern rectangle.
    # For V(i,j) above the eastern rectangle.
    def label(q,e):
        kind,i,j=e
        step=0,kind=='H'
        return e, (1 if q in (('Q',i-step[0],j-step[1]),
                              ('D',i+(kind=='H'),j+(kind=='V'))) else -1)
    return Arrangement(faces,('D',0,0),label)

def square_sides(e):
    kind,i,j=e
    if kind=='H':
        return ({('Q',i,j-1),('D',i+1,j)},{('Q',i,j),('D',i,j)})
    return ({('Q',i,j),('D',i,j+1)},{('Q',i-1,j),('D',i,j)})
def stack(active,signs,sides=square_sides):
    if not signs:
        return list(active)
    for e in signs:
        lo,hi=sides(e)
        if active-set(signs)-lo-hi:
            continue
        if not all(set.union(*sides(f)) & (lo|hi) in (lo,hi)
                   for f in signs if f!=e):
            continue
        def branch(pair):
            for f in signs:
                if f==e:
                    continue
                a,b=sides(f)
                if pair<=a|b:
                    if signs[f]<0:
                        a,b=b,a
                    return list(a&pair&active)+[f]+list(b&pair&active)
            return list(pair&active)
        if signs[e]<0:
            hi,lo=lo,hi
        return branch(lo)+[e]+branch(hi)
    raise AssertionError(active)
