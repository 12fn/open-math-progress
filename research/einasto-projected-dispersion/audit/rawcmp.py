from mpmath import mpf
import shape
for l in open('raw.txt'):
    n,R,a=l.split(); b=float(shape.moments(mpf(n),mpf(R)**2)[0]); print(n,R,a,b,'rel',float(a)/b-1)
