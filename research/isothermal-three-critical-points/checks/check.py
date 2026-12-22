#!/usr/bin/env python3
"""Exact verifier. Uses only the Python standard library."""
import json, re, sys
from fractions import Fraction as Q
from pathlib import Path

def require(cond, why):
    if not cond:
        raise ValueError(why)

# Coefficient vectors in increasing order. No division except over Q.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b):
    v = list(a) + [0]*max(0,len(b)-len(a))
    for j,x in enumerate(b):
        v[j] += x
    return trim(v)

def mul(a,b):
    v = [0]*(len(a)+len(b))
    for j,x in enumerate(a):
        for i,y in enumerate(b):
            v[i+j] += x*y
    return trim(v)

def rem(a,b):
    while len(a) >= len(b):
        a = add(a,mul((0,)*(len(a)-len(b))+(-Q(a[-1])/b[-1],),b))
    return a

def val(a,x):
    y = 0
    for c in reversed(a):
        y = y*x+c
    return y

def sg(x):
    return int(x>0)-int(x<0)

def variation(signs):
    u = [i for i in signs if i]
    return sum(x!=y for x,y in zip(u,u[1:]))

def sturm(f,l,r):
    """Plain Q Sturm chain, finite endpoints."""
    a,b = f, tuple(i*f[i] for i in range(1,len(f)))
    seq = [a]
    while b:
        seq.append(b)
        a,b = b,tuple(-v for v in rem(a,b))
    require(val(f,l)*val(f,r)!=0,'endpoint zero')
    def changes(x):
        return variation(sg(val(t,x)) for t in seq)
    return changes(l)-changes(r)

def box(a,l,r):
    """Horner bound on nonnegative interval."""
    u = v = 0
    for c in reversed(a):
        u,v = c+min(l*u,r*u), c+max(l*v,r*v)
    return u,v

class Field:
    """Evaluation at one isolated real root. No irreducibility assumption."""
    def __init__(self,f,l,r):
        self.f,self.l,self.r = f,Q(l),Q(r)
        require(0<=l<r and sturm(f,l,r)==1 and val(f,l)*val(f,r)<0,'bad isolator')
    def sign(self,v):
        if not v:
            return 0
        l,r = self.l,self.r
        f = self.f
        for _ in range(192):
            a,b = box(v,l,r)
            if a>0 or b<0:
                return sg(a)
            mid = (l+r)/2
            t = val(f,mid)
            if not t:
                return sg(val(v,mid))
            if sg(t)==sg(val(f,l)):
                l=mid
            else:
                r=mid
        # A proper factor may vanish at the selected root.
        a,b = f,v
        while b:
            a,b = b,rem(a,b)
        require(sturm(a,l,r)==1,'undecided sign')
        return 0
    def elem(self,v):
        return Num(self,rem(tuple(v),self.f))

class Num:
    def __init__(self,F,v):
        self.F,self.v = F,v
    def cv(self,y):
        return y.v if isinstance(y,Num) else (Q(y),)
    def __add__(self,y):
        return self.F.elem(add(self.v,self.cv(y)))
    __radd__=__add__
    def __neg__(self):
        return self*(-1)
    def __sub__(self,y):
        return self+-y
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        return self.F.elem(mul(self.v,self.cv(y)))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        v=self.F.elem([1])
        for _ in range(n):
            v=v*self
        return v
    def sign(self):
        return self.F.sign(self.v)

def sign(x):
    return x.sign() if isinstance(x,Num) else sg(x)

def radial(k,s,n,d=1):
    """Paper 60/65 divided by two, L=n/d, multiplied through by d."""
    if k==1:
        return [n*(4-2*s),n*(3*s-4),n*(1-s),-d*(1+s),d*s]
    return [n*(4-6*s),n*(7*s-4),n*(1-2*s),-d*(1+3*s),d*2*s]

def exterior(f):
    """Sturm in r over a real algebraic field, by positive rescaling.
    Also count the degree of gcd(f,f') from the last remainder."""
    a,b = f,[i*f[i] for i in range(1,len(f))]
    seq = [a]
    while b:
        seq.append(b)
        v = a[:]
        while len(v)>=len(b):
            # negative remainder taken after division. Each step scales
            # the dividend by abs(lc(b)), so signs are preserved.
            u = sign(b[-1])
            m = len(v)-len(b)
            v = [u*(t*b[-1]-(v[-1]*b[i-m] if i>=m else 0)) for i,t in enumerate(v)]
            while v and not sign(v[-1]):
                v.pop()
        a,b = b,[-t for t in v]
    c = variation(sign(val(g,2)) for g in seq)
    d = variation(sign(g[-1]) for g in seq)
    return c-d,len(a)-1

def disc4(f):
    # Explicit quartic discriminant, independent of the invariant formula.
    e,d,c,b,a = f
    return (256*a**3*e**3-192*a*a*b*d*e*e-128*a*a*c*c*e*e+144*a*a*c*d*d*e
            -27*a*a*d**4+144*a*b*b*c*e*e-6*a*b*b*d*d*e-80*a*b*c*c*d*e+
            18*a*b*c*d**3+16*a*c**4*e-4*a*c**3*d*d-27*b**4*e*e+
            18*b**3*c*d*e-4*b**3*d**3-4*b*b*c**3*e+b*b*c*c*d*d)

def cubic(k,s):
    # H coefficients in descending order
    if k==1:
        return -2*s+2*s*s,1+2*s*s,-4+6*s-2*s*s,2*s-2*s*s
    return -4*s+8*s*s,1+s,-4+10*s-6*s*s,2*s-2*s*s

def resultant(f):
    # Sylvester matrix of f (degree 4) and its derivative.
    v=f[::-1]
    w=[v[i]*(4-i) for i in range(4)]
    matrix=[]
    for row in (v,w):
        for j in range(8-len(row)):
            matrix.append([0]*j+row+[0]*(7-j-len(row)))
    det=1
    for j in range(7):
        i=next((i for i in range(j,7) if matrix[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            matrix[i],matrix[j]=matrix[j],matrix[i]
            det=-det
        det*=matrix[j][j]
        for i in range(j+1,7):
            scale=Q(matrix[i][j])/matrix[j][j]
            matrix[i]=[v-scale*w for v,w in zip(matrix[i],matrix[j])]
    return det

def identities(k,T,E):
    # Check by interpolation. Degree in s at most 8, degree in L at most 7.
    for s in range(9):
        a,b,c,d = cubic(k,s)
        D = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
        require(D==4*(1-s)*(1-(1+k)*s)**2*val(T,s),'T identity')
        require(disc4(radial(k,s,27))==19683*val(E,s),'edge identity')
        values = []
        for L in range(8):
            f = radial(k,s,L)
            h,g,j,i,u = f
            I = 12*u*h-3*i*g+j*j
            J = 72*u*j*h+9*i*j*g-27*u*g*g-27*i*i*h-2*j**3
            require(4*I**3-J**2==27*disc4(f),'invariants')
            require(resultant(f)==u*disc4(f),'resultant')
            values.append(disc4(f))
        # Coefficient of L^6 vanishes. L^0,L^1 vanish by inspection.
        for _ in range(6):
            values = [y-x for x,y in zip(values,values[1:])]
            if _==4:
                require(values[0]==120*(-4*k*s**3*(1-k*s)**3),'leading term')
        require(values==[0,0],'cubic degree bound')
        for x in range(7):
            N=(x+2)**3*(1-s-k*s*x)
            V=x*((1-k*s)*x-s)
            Np=3*(x+2)**2*(1-s-k*s*x)-k*s*(x+2)**3
            Vp=2*(1-k*s)*x-s
            require(Np*V-N*Vp==(x+2)**2*val((d,c,b,a),x),'derivative')
            for L in (0,1):
                require(val(radial(k,s,L),x+2)==L*V-N,'paper mapping')

def interval(entry,key,digits):
    v=entry[key]
    require(re.fullmatch(r'[0-9]+\.[0-9]{'+str(digits)+'}',v),key)
    return Q(v),Q(v)+Q(1,10**digits)

def verify(entry,k,verbose=True):
    require(set(entry)==set('k T E s r L lambda edge stationary slice folds tip edge_count cold hot cold_fold at_edge at_tip'.split()),'schema')
    require(entry['k']==k,'model')
    T,E=tuple(entry['T']),tuple(entry['E'])
    for f in (T,E):
        require(len(f)==5 and all(type(z)==int for z in f) and f[-1]!=0,'degree')
        require(sturm(f,Q(0),Q(1,20))==1,'threshold count')
    identities(k,T,E)
    t,U=interval(entry,'s',18)
    e,G=interval(entry,'edge',18)
    S=Q(1,50*k)
    require(0<Q(1,250)<e<G<S<t<U<Q(1,25)<Q(1,20),'threshold order')
    require(val(T,t)>0>val(T,U) and val(E,e)>0>val(E,G),'isolating signs')
    z=Field(T,t,U).elem([0,1])
    a,b,c,d=cubic(k,z)
    p,q=9*a*d-b*c,2*(b*b-3*a*c)
    require(q.sign()>0 and (p-4*q).sign()>0,'double root')
    require((a*p**3+b*p*p*q+c*p*q*q+d*q**3).sign()==0,'H')
    require((3*a*p*p+2*b*p*q+c*q*q).sign()==0,'H prime')
    require((6*a*p+2*b*q).sign()!=0,'H second')
    n=(p+2*q)**3*((1-z)*q-k*z*p)
    den=q*q*p*((1-k*z)*p-z*q)
    require(den.sign()>0,'positive denominator')
    for key,num,bottom in [('r',p+2*q,q),('L',n,den),('lambda',n,den)]:
        l,r=interval(entry,key,12)
        if key=='lambda':
            l,r=l*l,r*r
        require((num-l*bottom).sign()>0 and (num-r*bottom).sign()<0,key+' enclosure')
    require(exterior(radial(k,z,n,den))==(entry['tip'],2)==(1,2),'tip Sturm')
    w=Field(E,e,G).elem([0,1])
    require(exterior(radial(k,w,27))==(entry['edge_count'],1)==(2,1),'edge Sturm')
    def row(name,s,levels):
        v=[exterior(radial(k,s,L)) for L in levels]
        require(v==[(u,0) for u in entry[name]],name)
        if verbose:
            print(k,name,v)
    row('slice',S,[10,Q(324,25),14,18])
    row('cold',Q(1,250),[10,14])
    require(exterior(radial(k,Q(1,25),14))==(entry['hot'],0)==(1,0),'hot')
    row('at_edge',w,[10,14])
    row('at_tip',z,[10,14])
    B=Q(1,250)
    y=Field(cubic(k,B)[::-1],4,5).elem([0,1])
    top=(y+2)**3*(1-B-k*B*y)
    base=y*((1-k*B)*y-B)
    require(base.sign()>0 and (top-10*base).sign()>0 and (14*base-top).sign()>0,'cold level')
    require(exterior(radial(k,B,top,base))==(entry['cold_fold'],1)==(2,1),'cold fold')
    j,l=entry['stationary']
    require(4<=j<j+1<l,'ordered folds')
    for i,m in enumerate((j,l)):
        x=Field(cubic(k,S)[::-1],m,m+1).elem([0,1])
        n=(x+2)**3*(1-S-k*S*x)
        d=x*((1-k*S)*x-S)
        low,high=[(10,Q(324,25)),(14,18)][i]
        require(d.sign()>0 and (n-low*d).sign()>0 and (high*d-n).sign()>0,'fold level')
        require(exterior(radial(k,S,n,d))==(entry['folds'][i],1)==(2,1),'fold Sturm')
    require(len(entry['folds'])==2,'extra fold')
    if verbose:
        print(k,'tip, edge, both folds and all simple cells verified')

def check(data,verbose=True):
    require(len(data)==2,'two models')
    require(Q(18,5)**2==Q(324,25),'squared momentum')
    for k,e in enumerate(data,1):
        verify(e,k,verbose)

if __name__=='__main__':
    check(json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')).read_text()))
