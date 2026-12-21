"""Check every parameter via affine identities. No finite sampling in these proofs."""
from collections import Counter
from dataclasses import dataclass
from table import cases,small
from endpoints import scheme,positions

if not __debug__:
    raise RuntimeError("Run without -O")

@dataclass(frozen=True)
class A:
    # a*x+b, x any nonnegative integer
    a:int
    b:int
    def __add__(self,y):
        y=lin(y)
        return A(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):
        return A(-self.a,-self.b)
    def __sub__(self,y):
        return self+-y
    def __rsub__(self,y):
        return y+-self
    def __rmul__(self,x):
        assert isinstance(x,int)
        return A(x*self.a,x*self.b)
    def __le__(self,y):
        d=y-self
        return d.a>=0 and d.b>=0
    def __ge__(self,y):
        return lin(y)<=self
    def __lt__(self,y):
        return self+1<=y
    def __gt__(self,y):
        return lin(y)<self

def lin(y):
    if isinstance(y,int):
        return A(0,y)
    assert type(y)==A
    return y

class Identity(Counter):
    # Take finite differences with step 1 or 2.
    # An interval [l,l+step,...,l+(L-1)*step] contributes +1 at l
    # and -1 at l+step*L. Any finite multiset is recovered by prefix
    # summation within each residue, so zero coefficients suffice.
    def __init__(self,step=1):
        super().__init__()
        self.step=step
    def run(self,l,L,sign=1):
        assert L>=0
        self[lin(l)]+=sign
        self[lin(l+self.step*L)]-=sign
    def point(self,i,sign=1):
        self.run(i,1,sign)
    def check(self):
        assert all(c==0 for c in self.values()),self

def check_endpoints():
    for s in (1,2,3):
        p=positions(s)
        assert sorted(y-x for x,y in p)==list(range(1,s+1))
        assert sorted(i for pair in p for i in pair)==list(range(1,2*s))+[2*s+int(s>1)]
    for b in range(4):
        a=A(1,1)
        s=4*a+b
        runs,pairs=scheme(a,b)
        pos,diff=Identity(),Identity(2)
        for x,y,L in runs:
            pos.run(x,L)
            pos.run(y-L+1,L)
            diff.run(y-x-2*L+2,L)
        for x,y in pairs:
            pos.point(x)
            pos.point(y)
            diff.point(y-x)
        pos.run(1,2*s-1,-1)
        pos.point(2*s+int(b>=2),-1)
        diff.run(1,2*a+(b+1)//2,-1)
        diff.run(2,2*a+b//2,-1)
        pos.check()
        diff.check()

def check_middle(r,h,offset):
    key=str(r)+('eo'[h] if r>=9 else '')
    n=A(1,3 if key=='9e' else 1)
    t=2*n+h
    v=18*t+r
    H=9*t+r//2
    s,g,e,typ,J,L,k=cases(t,n)[key]
    assert 0<s and 3*s<H
    assert k==5*t+offset
    assert 5*t+(5*r+19)//18-2<=k<=5*t+(5*r+19)//18
    N=H-2*s
    assert k<=N+1 and s<N
    balance=Identity()
    balance.run(s+1,N-s,-1)
    if r%3==0:
        q=6*t+r//3
        assert 3*q==v and s<q and k<=q<=N
        balance.point(q)
    assert typ in ('A','B','C') and e in (0,1)
    X=s+1
    Y=s+2*t+2+g
    Z=X+Y+t
    for z in (X,Y,Z):
        balance.run(z,2*t+1)
    if not k<=Z:
        assert typ=='C' and 2*t in J and k==Z+1
    prev=-1
    for j in J:
        assert prev<j<=2*t
        prev=j
        l=j+t+e
        if not l<=2*t:
            l=l-2*t-1
        assert 0<=l<=2*t
        m=3*t-j-l
        x=X+(m if typ=='C' else j)
        y=Y+(m if typ=='A' else l)
        for z in (x,y,x+y):
            balance.point(z,-1)
    for x,y in L:
        z=x+y
        if not z<=H:
            z=v-z
        assert k<=z<=H and 1<=x<=H and 1<=y<=H
        for d in (x,y,z):
            balance.point(d)
    balance.check()

def check_small():
    assert set(small)=={2,4}
    for t,rows in small.items():
        v=18*t+9
        used=[]
        for x,y in rows:
            z=min(x+y,v-x-y)
            assert z>=5*t+1
            used.extend((x,y,z))
        assert sorted(used)==[i for i in range(t+1,7*t+5) if i!=v//3]

if __name__=='__main__':
    check_endpoints()
    check_small()
    for r,even,odd in [(1,0,0),(3,1,1),(7,3,3),(9,1,2),(13,3,4),(15,3,3)]:
        for h,offset in enumerate((even,odd)):
            check_middle(r,h,offset)
    print("All endpoint, middle and small-case certificates verified.")
