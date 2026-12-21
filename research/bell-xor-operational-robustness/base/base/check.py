"""Standard-library verifier. No calls to numerical search or to base/."""
import json
from collections import defaultdict
from itertools import product
from math import prod, gcd, isqrt
from fractions import Fraction as Q
from univar import P, X
from values import pairs, other

if not __debug__:
    raise RuntimeError("keep assertions enabled")

# Werner-Wolf orbits via elementary generators, independent of groups.py

def ww_orbits():
    flips = [sum(((u>>i)&1)<<u for u in range(16)) for i in range(4)]
    idx = [[u^(1<<i) for u in range(16)] for i in range(4)]
    for i in range(3):
        idx.append([u^((3<<i) if ((u>>i)&3) in (1,2) else 0) for u in range(16)])
    remaining=set(range(65536))
    sizes,labels={},{}
    while remaining:
        n=min(remaining)
        seen={n}
        todo=[n]
        while todo:
            m=todo.pop()
            out=[m^k for k in flips+[65535]]
            out.extend(sum(((m>>i)&1)<<j for j,i in enumerate(v)) for v in idx)
            for z in out:
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        assert seen<=remaining
        sizes[n]=len(seen)
        labels.update(dict.fromkeys(seen,n))
        remaining-=seen
    return sizes,labels

E=[x for x in range(32) if x.bit_count()%2==0]

def c(n,x):
    assert x in E
    return (-1)**(x.bit_count()//2+((n>>(x&15))&1))

def check_map(n,m,p,a,k,b):
    assert sorted(p)==list(range(5)) and a in E and 0<=k<16 and b in (0,1)
    for x in E:
        y=a^sum(((x>>j)&1)<<i for i,j in enumerate(p))
        assert c(m,x)==(-1)**(b+(x&k).bit_count())*c(n,y), 'sign transformation'

def maps():
    out={}
    with open('maps.txt') as f:
        assert f.readline().split()==['seed','row','p','a','k','c']
        for line in f:
            n,m,p,a,k,b=line.split()
            n,m=int(n),int(m)
            args=list(map(int,p)),int(a),int(k),int(b)
            assert m not in out and n!=m
            check_map(n,m,*args)
            out[m]=(n,*args)
    return out

def family(n,labels):
    # Puncture each possible coordinate by moving it into the fifth slot.
    def swap(i):
        return sum(((n>>((u&~(1<<i))|((u.bit_count()%2)<<i)))&1)<<u
                   for u in range(16))
    return {labels[q] for q in [n]+[swap(i) for i in range(4)]}

def psd(A):
    # Schur complement with no pivoting. Count the positive pivots.
    A=[list(map(Q,row)) for row in A]
    rank=0
    while A:
        r=A[0]
        assert r[0]>=0, 'negative pivot'
        if r[0]:
            rank+=1
            A=[[x-y*v[0]/r[0] for x,y in zip(v[1:],r[1:])] for v in A[1:]]
        else:
            assert not any(r), 'nonzero row at zero pivot'
            A=[v[1:] for v in A[1:]]
    return rank

def gram(n,t,record):
    d,rows=record
    assert type(d)==int and d>0 and len(rows)==16
    assert all(len(row)==8 and all(type(x)==int for x in row) for row in rows)
    total=defaultdict(Q)
    ranks=[]
    for j in (0,1):
        G=rows[8*j:8*j+8]
        assert G==list(map(list,zip(*G)))
        ranks.append(psd(G))
        L=[u for u in range(16) if u.bit_count()%2==j]
        for h,u in enumerate(L):
            for l,v in enumerate(L):
                # exponent of each sine is 0, 1 or 2. Cosine exponent is complementary.
                e=tuple(((u>>i)&1)+((v>>i)&1) for i in range(4))
                total[e]+=Q(G[h][l],d)+c(n,u+16*j)*c(n,v+16*j)
                if u==v:
                    total[e]-=t
    assert not any(total.values()), 'incorrect Gram identity'
    return tuple(ranks)

# Entries are (d,k,v). Each unnormalized vector is (1,sqrt(k)*v_i(sqrt(d))).

def tangents():
    h=X
    a,b=(h-3)*Q(1,6),(-h-3)*Q(1,6)
    return {
        0:(2,1,[0]*5),
        3:(2,2,[0,Q(1,2),Q(1,2),Q(1,2),Q(1,2)]),
        15:(2,1,[0,0,1,1,1]),
        23:(2,1,[1,1,1,Q(1,2),-1]),
        25:(33,3,[a,a,b,Q(1,3),b]),
        27:(2,1,[1,h-1,h+1,h*Q(1,2),-1]),
        60:(2,1,[0,0,1,-1,1]),
        129:(2,1,[1,1,1,0,1]),
        300:(2,1,[1,0,1,-1,-1]),
        301:(2,2,[0,1,Q(1,2),1,Q(-1,2)]),
        831:(2,1,[0,1,1,1,-1]),
        854:(2,1,[1,-1,-1,1,0]),
        857:(2,1,[0,0,1,1,-1]),
        6014:(2,1,[1,1,1,1,1])
    }

def witness(n,t):
    # tangent_i = sqrt(k)*v_i(sqrt(d)). Each term has even degree.
    d,k,v=tangents()[n]
    v=list(map(P,v))
    R=sum(c(n,x)*k**(x.bit_count()//2)*prod(v[i] for i in range(5) if x>>i&1)
          for x in E)
    D=prod(1+k*w**2 for w in v)
    assert not (R**2-t*D)%(X**2-d), 'wrong attaining vector'

def interval(f,l,h):
    assert l<=h
    a=b=Q(0)
    for x in reversed(f):
        L=[u*v for u in (l,h) for v in (a,b)]
        a,b=min(L)+x,max(L)+x
    return a,b

def isolate(g,l,h):
    assert 0<l<h and g.at(l)*g.at(h)<0
    a,b=interval(g.der(),l,h)
    assert a*b>0, 'root separation'

def irreducible(g):
    # Modular trial divisions suffice even for the two larger degrees.
    assert all(x.denominator==1 for x in g)
    a=list(map(int,g))
    assert gcd(*a)==1 and a[-1]>0
    if len(a)==2:return
    def factor(p,f):
        r=a[:]
        for i in reversed(range(len(f),len(a))):
            for j,x in enumerate(f):
                r[i-len(f)+j]-=x*r[i]
        return all(x%p==0 for x in r[:len(f)])
    for p in (3,5,7,11,13,17):
        if a[-1]%p and not any(factor(p,f) for k in range(1,(len(a)-1)//2+1)
                                for f in product(range(p),repeat=k)):
            break
    else:raise AssertionError("no modular certificate")
    norm=(-1)**(len(g)-1)*g[0]/g[-1]
    assert norm<0 or any(isqrt(x)**2!=x for x in [norm.numerator,norm.denominator])
    return p

def reduced(n,groups):
    assert sorted(sum(groups,()))==list(range(5))
    coeff={}
    sums=defaultdict(int)
    for x in E:
        e=tuple(sum((x>>i)&1 for i in block) for block in groups)
        coeff.setdefault(e,c(n,x))
        assert coeff[e]==c(n,x), "block is not symmetric"
        sums[e]+=c(n,x)
    return sums

def diagonal_checks():
    # Compute the two entries squared or the two squared eigenvalue terms
    # directly from signs, after setting equal the vectors of each block.
    y=X
    for n in [1,59520]:
        H=reduced(n,[(0,1,2,3,4)])
        F=sum(v*y**((4-i)//2)*(1-y)**(i//2) for (i,),v in H.items())
        assert y*F**2==other()[n][1]
    H=reduced(129,[(0,1,2,4),(3,)])
    # Here y = sine^2, with a common cos*sin removed in the second component.
    A=sum(H[i,0]*y**(i//2)*(1-y)**((4-i)//2) for i in (0,2,4))
    B=sum(H[i,1]*y**((i-1)//2)*(1-y)**((3-i)//2) for i in (1,3))
    assert A**2+y*(1-y)*B**2==4-3*(1-4*y*(1-y))**2
    for n,(f,U,V) in pairs().items():
        H=reduced(n,[(0,1,4),(2,3)])
        A,C=[H[0,j]*(1-y)+H[2,j]*y for j in [0,2]]
        B=(H[1,1]*(1-y)+H[3,1]*y)*Q(1,2)
        assert (1-y)*(A+C)**2==4*U
        assert (1-y)*(A-C)**2+4*y*B**2==4*V
    for n,groups in [(281,[(0,1),(2,3),(4,)]),(1102,[(0,4),(2,3),(1,)])]:
        H=reduced(n,groups)
        # The two bilinear expressions in the doubled angles.
        # Evaluate on three spanning choices of (1,cos,sin) per angle.
        for a,b in product([(1,0),(0,1),(1,1)],repeat=2):
            x,u=Q(a[0]**2-a[1]**2,sum(a)),Q(2*a[0]*a[1],sum(a))
            z,v=Q(b[0]**2-b[1]**2,sum(b)),Q(2*b[0]*b[1],sum(b))
            A,B=[Q(sum(H[i,j,k]*a[0]**(2-i)*a[1]**i*b[0]**(2-j)*b[1]**j
                       for i,j in product(range(3),repeat=2)),sum(a)*sum(b)) for k in (0,1)]
            if n==281: assert (A,B)==(-x-u*v,v-u*z)
            else: assert (A,B)==(1-(1+x)*(1-z)/2-u*v,u+v)

# First three digits after the point in disjoint width-1/1000 intervals.
# The index indicates which of the roots yields the maximum.
ROOTS={1:([93,763],1),59520:([408],0),281:([720],0),1102:([135],0),
       14:([376,766,923],0),2177:([417,710],0),4110:([175,313,911],1)}

def bisect(f,l,h,steps):
    assert f.at(l)*f.at(h)<0
    s=f.at(l)>0
    for i in range(steps):
        m=(l+h)/2
        v=f.at(m)
        if not v:return m,m
        if (v>0)==s:l=m
        else:h=m
    return l,h

def parameter(n,steps=80):
    f=(pairs() if n in (14,2177,4110) else other())[n][0]
    js,w=ROOTS[n]
    j=js[w]
    return bisect(f,Q(j,1000),Q(j+1,1000),steps)

def below(t,u,v):
    # sqrt(u)+sqrt(v)<sqrt(t)
    assert min(u,v)>=0 and t>u+v and (t-u-v)**2>4*u*v

def stationary(n,g,lo,hi):
    y=X
    left=-1 if n==1102 else 0
    two=n in (14,2177,4110)
    if two:
        f,U,V=pairs()[n]
        D={14:81*y**3*(4*y-3),2177:9*(y-1)**3,
           4110:9*(4*y-3)**2*(1+2*y)**2}[n]
        assert U.der()**2*V-V.der()**2*U==D*f
        for q in (0,Q(3,4),1):
            below(lo**2,U.at(q),V.at(q))
        A,B=U*(U.der()-V.der())**2,U.der()**2
    else:
        f,A,B=other()[n]
        D={1:5*(5-20*y+14*y**2),59520:5*(6*y**2-5),
           281:(y**2-2*y-1)*(y**2+3)*Q(1,2),1102:P(1)}[n]
        assert A.der()*B-A*B.der()==D*f
        for q in (left,1):
            assert A.at(q)<lo**2*B.at(q)
        if n==1102:assert lo**2>2
    assert f.at(left)*f.at(1)!=0
    # Descartes after y=(left+x)/(1+x), x positive.
    F=sum(a*(left+X)**i*(1+X)**(len(f)-1-i) for i,a in enumerate(f))
    signs=[a>0 for a in F if a]
    J,w=ROOTS[n]
    assert sorted(set(J))==J and len(J)==sum(a!=b for a,b in zip(signs,signs[1:]))
    for i,j in enumerate(J):
        l,h=Q(j,1000),Q(j+1,1000)
        assert left<l<h<1
        isolate(f,l,h)
        if i!=w:
            if two:below(lo**2,interval(U,l,h)[1],interval(V,l,h)[1])
            else:assert interval(A,l,h)[1]<lo**2*interval(B,l,h)[0]
    if two:
        j=J[w]
        l,h=Q(j,1000),Q(j+1,1000)
        for H in [U,V]:assert interval(H,l,h)[0]>0
        assert interval(U.der()*V.der(),l,h)[1]<0
    # T=A/B at that root. The denominator is certified positive.
    l,h=parameter(n)
    a,b=interval(A,l,h)
    c0,d=interval(B,l,h)
    assert c0>0 and lo**2*d<a<=b<hi**2*c0
    assert not sum(q*A**i*B**(len(g)-1-i) for i,q in enumerate(g))%f

def verify(table,grams,changes,verbose=True):
    sizes,labels=ww_orbits()
    assert len(sizes)==39 and sum(sizes.values())==65536
    diagonal_checks()
    rows=set()
    sources=set()
    prev=0
    assert len(table)==14
    for center,coeff,families in table:
        g=P(coeff)
        assert len(g)==len(coeff)>=2 and all(type(x)==int for x in coeff)
        p=irreducible(g)
        rad=Q(1,2*10**12)
        lo,hi=Q(center)-rad,Q(center)+rad
        assert prev<lo
        prev=hi
        isolate(g,lo**2,hi**2)
        group=[]
        for seed,L in families.items():
            n=int(seed)
            assert 0<=n<65536 and n not in sources
            sources.add(n)
            assert family(n,labels)==set(L)
            for m in L:
                assert m in sizes and m not in rows
                if m!=n:
                    s,*args=changes[m]
                    assert s==n
                    check_map(n,m,*args)
                rows.add(m)
                group.append(m)
            if len(g)==2:
                t=-g[0]/g[1]
                witness(n,t)
                if n in (0,129):assert t=={0:1,129:4}[n]
                else:gram(n,t,grams[seed])
            else:stationary(n,g,lo,hi)
        if verbose:print(center,sorted(group),coeff,'mod '+str(p) if p else '')
    assert rows==sizes.keys() and sources==tangents().keys()|ROOTS.keys()
    assert set(grams)=={str(x) for x in tangents() if x not in (0,129)}
    assert set(changes)==rows-sources
    if verbose:print('Verified 65536 words, 39 rows, 21 families, 14 different maxima.')

def read(path):
    with open(path) as f:return json.load(f)

if __name__=='__main__':
    verify(read('table.json'),read('grams.json'),maps())
