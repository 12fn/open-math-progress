"""Zero-based ranks. Each triple is (path rank, R, S)."""
def magic(n):
    # 3 permutations with total floor/ceil of 3(n-1)/2
    for i in range(n):
        j = (i+n//2)%n
        k = n-1-(2*i%n) - (i>=n//2 and n%2==0)
        yield i,j,k

def runs(n):
    t=n//4
    if n==3:return [(i,i+d,1) for i,d in enumerate([4,2,3,-2,-4,-3])]
    if n%4==1:
        return [(0,t,t-1),(t,0,t-1),(2*t-1,5*t+1,t+1),
                (3*t+1,4*t+2,t-1),(4*t,7*t+1,t+1),
                (5*t+1,2*t-1,t),(6*t+1,3*t,t+2),
                (7*t+3,6*t+2,t-1),(t-1,3*t-1,1),(3*t,t-1,1)]
    half=[(0,3*t+2,t+1),(t+2,2*t+3,t-1),(4*t+4,7*t+6,t),
          (5*t+5,6*t+6,t),(t+1,5*t+4,1),(2*t+1,6*t+5,1),(2*t+2,4*t+3,1)]
    return half+[(y,x,k) for x,y,k in half]

def translate(row,c):
    return tuple(i+c for i in row)

def mirror(row,n):
    return tuple(n-1-i for i in row)

B4=[(0,1,2),(1,2,3),(2,3,1),(3,0,0)]
def four(x,y,z):
    for i in range(4):
        yield [translate(B4[(i+j)%3 if i<3 else 3],v)
               for j,v in enumerate((x,y,z))]

def base8():
    for i,(y,z) in enumerate([
            ((5,0,1),(3,4,2)),((4,3,5),(0,3,0)),
            ((1,2,0),(5,0,4)),((0,1,2),(2,7,6)),
            ((3,6,3),(6,5,7)),((7,4,4),(1,6,5)),
            ((6,5,7),(4,1,1)),((2,7,6),(7,2,3))]):
        yield [translate(B4[i%4],4 if i<4 else 0),y,z]

def base16():
    for i,(y,z) in enumerate([
            ((3,0,0),(10,15,14)),((7,2,3),(8,9,7)),
            ((0,1,2),(15,12,15)),((5,6,4),(11,4,6)),
            ((6,3,6),(3,8,4)),((2,5,5),(14,13,12)),
            ((1,4,1),(9,14,13)),((4,7,7),(2,5,5))]):
        x=translate(B4[i%4],4*(i//4))
        y=mirror(y,8) if i in (2,5,6) else translate(y,8)
        yield [x,y,z]
        yield [mirror(x,16),mirror(y,16),mirror(z,16)]

def split(a):
    q=3*a
    mid=q//2-6
    # Outer six ranks at either end, twelve in the middle.
    A=[(0,1,2),(1,2,0),(2,3,4),(3,4,5),(4,5,3),(5,0,1)]
    for i,z in enumerate([(11,6,7),(9,4,5),(4,11,9),(5,0,1),(6,1,2),(1,8,6)]):
        yield [A[i],translate(A[3*(i//3)+(i+1)%3],q-6),translate(z,mid)]
    for group in [[(0,3,0),(7,10,10),(8,5,8)],[(2,7,3),(3,2,4),(10,9,11)]]:
        yield [translate(z,mid) for z in group]
    n=a//8-1
    for x,y,k in runs(n):
        for i in range(k):
            u=x+i
            v=y+k-1-i
            yield from four(*(q//2-2+4*j for j in (v-u,n+2+u,-n-2-v)))

def triples(a):
    for width,base in [(4,lambda:four(0,0,0)),(8,base8),(16,base16)]:
        if a%width==0 and (a//width)%2:
            h=a//width
            for p in magic(h):
                for row in base():
                    yield [translate(z,width*(i*h+p[i])) for i,z in enumerate(row)]
            return
    yield from split(a)

def ranks(a,b):
    N=a*b
    if a%4==2:
        r=a//2
        for i,p in enumerate(magic(r)):
            L=[j*r+x for j,x in enumerate(p)]
            for j in range(3,b,2):
                L.extend([j*r+i,(j+2)*r-1-i])
            for s in [0,1]:
                yield [(2*x+s,2*x+1-s,2*x+1-s) for x in L]
    else:
        w=(b-3)*a//2
        for i,row in enumerate(triples(a)):
            L=[translate(z,w) for z in row]
            for j in range((b-3)//2):
                z=translate(B4[i%4],a*j+4*(i//4))
                L.extend([z,mirror(z,N)])
            yield L
