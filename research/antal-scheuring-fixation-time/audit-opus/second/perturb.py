"""Differentiate the exact continuant in verify.py at a=0. No rounding."""
from verify import solve,trunc

class Jet:
    def __init__(self,x,dx=0):
        self.x,self.dx=x,dx
    def __add__(self,b):
        return Jet(self.x+b.x,self.dx+b.dx) if isinstance(b,Jet) else Jet(self.x+b,self.dx)
    __radd__=__add__
    def __neg__(self):return Jet(-self.x,-self.dx)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        if isinstance(b,Jet):
            return Jet(self.x*b.x,self.dx*b.x+self.x*b.dx)
        return Jet(self.x*b,self.dx*b)
    __rmul__=__mul__
    def __lt__(self,b):return self.x<(b.x if isinstance(b,Jet) else b)
    def __gt__(self,b):return self.x>(b.x if isinstance(b,Jet) else b)

b=10**10
p=(Jet(0,b),b,5959814,9983794352)
A,B,T,D,_,_=solve(2494,p)
assert B>D>T and A>D
print('N=2494 at (0,1,.0005959814,.9983794352), change only a')
B=Jet(B)  # product of g entries is constant in a
for name,x in [('N*A',A),('N*B',B),('T/T0',T)]:
    v=(x.dx*D.x-x.x*D.dx)
    if x is T: assert -1872*D.x**2 < v < -1871*D.x**2
    print('d/da',name,'truncated toward zero:',('-' if v<0 else '')+trunc(abs(v),D.x**2))
