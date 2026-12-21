"""Independent certificate reader. Uses rational arithmetic and Bernstein bounds."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import sys

half = F(1,2)
counts = [0,0,0]

def check(ok):
    if not ok:
        raise ValueError('invalid certificate')

def angular(p,q,W,J):
    """Prove |1/2+p exp(iu)-q exp(3iu)| + sqrt(J) < W for all u."""
    # Cubic in cos(u) on [-1,1], written in the Bernstein basis via
    # endpoint values and slopes. Every range is a convex hull of controls.
    left, right = (half-p+q)**2, (half+p-q)**2
    a = left + 2*(p-9*q+8*p*q)/3
    b = right - 2*(p-9*q-8*p*q)/3
    s = W**2+J
    check(W > 0 and W**2 > J)
    bound = 4*W**2*J
    def cover(A,B,C,D,depth):
        counts[2] += 1
        gap = s - max(A,B,C,D)
        if gap > 0 and gap**2 > bound:
            return
        check(depth < 24)
        # de Casteljau at 1/2, exact rationals.
        l,m,r = (A+B)/2,(B+C)/2,(C+D)/2
        y,z = (l+m)/2,(m+r)/2
        mid = (y+z)/2
        cover(A,l,y,mid,depth+1)
        cover(mid,z,r,D,depth+1)
    cover(left,a,b,right,0)

def visit(box,stream):
    key = next(stream)
    if key in ('x','b','d'):
        axis = ('x','b','d').index(key)
        lo,hi = box[axis]
        mid = F(((lo+hi)*5000).__floor__(),10000)
        check(lo < mid < hi)
        for interval in ((lo,mid),(mid,hi)):
            child = list(box)
            child[axis] = interval
            visit(child,stream)
        return
    (x,X),(b,B),(d,D) = box
    E = half**2-b**2-6*d**2
    if key == '-':
        check(E < 0)
        counts[0] += 1
        return
    check(E >= 0)
    t = F(int(key),10000)
    check(0 <= t <= F(3,4))
    y = t*t/2
    L = max(half, (half+b*t-D*t**3-t**7/125)*(1-y*(1-y*(1-y/3)/2)))
    W = L*(1+(x/4)**2)**8-F(3,10000)
    J = E*(F(103,1000)*X**5)**2
    for p,q in product((x*b,X*B),(d*x**3,D*X**3)):
        angular(p,q,W,J)
    counts[1] += 1

def main(path):
    rows = (sys.stdin.read() if path == "-" else Path(path).read_text()).splitlines()
    check(len(rows) == 6)
    ds = ['0','.105','.124','.14','.16','.18','.205']
    rs = ['.75','.68','.61','.54','.48','.42']
    for i,row in enumerate(rows):
        stream = iter(row.split())
        visit([(F(rs[i]),F('1.7')),(F(0),half),(F(ds[i]),F(ds[i+1]))],stream)
        check(next(stream,None) is None)
    print('PASS excluded by norm, by witnesses, angular nodes:', *counts)

if __name__ == '__main__':
    try:
        main(sys.argv[1])
    except (ValueError, StopIteration):
        sys.exit('REJECT')
