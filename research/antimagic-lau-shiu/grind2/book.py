"""Appendix for b=1. This is outside the positive-s parameter range."""
from ranks import magic

def four(a,m):
    if a==2 and not m%2:
        for t in (0,1):
            row=[1+t,3+t,4*m+2-t]
            for j in range(1,m-1):
                r=t if j%2 else 1-t
                row.extend([2*(j+1)+1+r,2*(2*m-j)+2-r])
            row.extend([2*m+1+2*(1-t),2*m+2+2*t])
            yield row
        return
    if a%4!=2 or m<max(3,a-1) or not m%2:raise ValueError('no book construction here')
    r=a//2
    for i,triple in enumerate(magic(r)):
        levels=list(triple)+[i,r-1-i]*((m-3)//2)
        for t in (i,a-1-i):
            row=[1+t]
            for j,c in enumerate(levels):
                z=2*c+int((j<(m+a-1-2*i)//2) == (t==i))
                move=3*a if m==3 and j==1 else 0
                row.extend([(j+1)*a+1+z+move,(2*m-j+1)*a-(z^1)-move])
            yield row
