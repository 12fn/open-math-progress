# GF(9) as a+bi, i^2=-1
def add(x,y):
    return (x+y)%3 + 3*((x//3+y//3)%3)
def neg(x):
    return (-x)%3+3*(-(x//3)%3)
def mul(x,y):
    return ((x%3)*(y%3)-(x//3)*(y//3))%3+3*((x%3*(y//3)+y%3*(x//3))%3)
def inv(x):
    return next(y for y in range(9) if mul(x,y)==1)
def dot(x,y):
    s=0
    for a,b in zip(x,y):
        s=add(s,mul(a,b))
    return s
def normal(x):
    t=inv(next(a for a in x if a))
    return tuple(mul(t,b) for b in x)
def cross(x,y):
    return normal([add(mul(x[j],y[k]),neg(mul(x[k],y[j]))) for j,k in [(1,2),(2,0),(0,1)]])
pts=[(1,x,y) for x in range(9) for y in range(9)]+[(0,1,x) for x in range(9)]+[(0,0,1)]
line={p:{q for q in pts if not dot(p,q)} for p in pts}
