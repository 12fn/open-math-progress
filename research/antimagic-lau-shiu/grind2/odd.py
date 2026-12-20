"""Enlarge odd-m slab certificates using label blocks in the order of edge slots."""
from low import tables
from ranks import magic

def three(a,b,m):
    D=(m-b)&-(m-b)
    h=a//D
    G,X=tables('slab')[b,m,D,int(h%2==0)]
    p=b*(2*m+1);n=(2*m+1)*D
    for c in range(D):
        for l,(f,g,t) in enumerate(magic(h)):
            w=0 if h%2 else 1-2*(c%2)
            if w<0:f,g,t=h-1-g,h-1-f,h-1-t
            T=[f,g,t]+[l,h-1-l]*((b-3)//2)
            for i,z in enumerate(T):
                delta=w*(n//2) if l>=h//2 and i<2 else 0
                def label(pos,negative,offset):
                    rank=(X[c*p+pos]+n-1)//2
                    return 1+(G[pos]+b//2)*h*n+rank+offset+(h-1-z if negative else z)*n
                row=[label(i,False,delta)]
                for j in range(m):
                    for v in range(2):
                        pos=b+2*b*j+b*v+i
                        row.append(label(pos,j==0 or (j%2)^v,-delta if not j else 0))
                yield row
