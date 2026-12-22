"""Independent arithmetic checks for the finite bound table and exact winners."""
from base.general import index, cells
from check import balanced


def round_up(a,b):
    return -(-a//b)


def bound(h):
    H = h-1
    n = 4*h+2
    def rail(t,k):
        # t is mass INCLUDING the segment, viewed toward the child.
        ext = t==k
        l = k if ext else k-1
        v = n*l + round_up(n*(2*l+1)*(k+2),2)
        for i in range(l):
            # compute size beyond each step, viewed from the parent
            d = 4*(t-i)
            v += round_up((l+2)*d*(n-d),2*(l-i))
            d -= 2
            v += round_up((l+2-ext)*d*(n-d),2*(i+1))
        return v

    # limbs[t] contains (length, weight, upper cost) records.
    limbs = {0: [(0,2,n)]}
    value = {}
    answer = 0
    for s in range(1,H-1):
        full = [(k,6 if k==1 else k+2,rail(s,k)+value[s-k,k]) for k in range(1,s)]
        full.append((s,s+2,rail(s,s)))
        # Remove options no better than interpolating the two extreme lengths.
        limbs[s] = [(j,w,c) for j,w,c in full if j in (1,s) or
                    (s-1)*c > (s-j)*full[0][2]+(j-1)*full[-1][2]]
        # For each choice generate an affine bound in the parent length k,
        # numerator over 36. W_parent=k+2 plus 3 at k=1.
        X = n-4*s-4
        first = 0
        lines = []
        for a in range(s//2+1):
            b = s-a
            Y,Z = 4*a+2,4*b+2
            p = X*Y+Y*Z+Z*X
            dx,dy,dz = p+3*Y*Z,p+3*Z*X,p+3*X*Y
            for j,w,c in limbs[a]:
                for i,z,d in limbs[b]:
                    factor = 24*p*(j+1)*(i+1)
                    const = factor+24*p+2*dx+w*dy+z*dz+36*(c+d)
                    slope = factor+dx
                    first = max(first,slope+const+3*dx)
                    lines.append((slope,const))
        value[s,1] = round_up(first,36)
        for k in range(2,H-s):
            value[s,k] = round_up(max(m*k+p for m,p in lines),36)
        for k in range(1,H-s):
            r = H-s-k
            if r<=s:
                answer = max(answer,value[r,k]+value[s,k]+rail(s+k,k))
    return answer


def verify():
    with open('bounds.txt') as f:
        rows = [tuple(map(int,row.split())) for row in f]
    assert [h for h,_ in rows] == list(range(6,121))
    for h,expected in rows:
        assert expected == bound(h), h
    print('Second DP with unbounded integers agrees at all 115 sizes')
    for h in range(3,121):
        centers = [(0,0)]
        for i,(u,v) in enumerate(((0,2),(3,-1),(-3,-1))):
            centers.extend((u*j,v*j) for j in range(1,1+(h-1+i)//3))
        assert index(cells(centers)) == balanced(h), h
    print('Balanced values agree with six-state determinants at all 118 sizes')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable Python assertions')
    verify()
