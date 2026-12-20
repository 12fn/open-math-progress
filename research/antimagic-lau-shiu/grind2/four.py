"""Path label then alternating u,v spokes in column order."""
from ranks import magic, ranks

def odd_rows(a,b):
    for i,p in enumerate(magic(a)):
        L=[j*a+x for j,x in enumerate(p)]
        for j in range(3,b,2):
            L.extend([j*a+i,(j+2)*a-1-i])
        yield L

def four(a,b,m):
    N=a*b
    K=(2*m+2)*N+1
    # lower spokes initially at u, switch the pair of blocks with gap 3N if necessary
    U=((m+1)**2*N+m+1+(N-1 if m%2==0 else 0))//2
    V=(N+1)+m*K-U
    flip=min(abs(U-b*K),abs(V-b*K))<=3
    def pair(j,r,s):
        lo=(j+1)*N+1+r
        hi=(2*m-j)*N+1+s
        if flip and j==m-2:
            return [lo+3*N,hi-3*N]
        return [lo,hi]
    if m%2:
        for group in odd_rows(a,b):
            for x in group:
                row=[x+1]
                for j in range(m):
                    r=N-1-x if j%2==0 else x
                    row+=pair(j,r,r)
                yield row
    else:
        for group in ranks(a,b):
            for x,y,z in group:
                row=[x+1]+pair(0,x,y)
                for j in range(1,m-1):
                    r=N-1-x if j%2==0 else x
                    row+=pair(j,r,N-1-r)
                row+=[m*N+1+2*(N-1-x),m*N+2+2*(N-1-z)]
                yield row
