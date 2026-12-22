"""Generate coefficient digests. Pack x-powers into fixed-width limbs."""
from math import lcm
from hashlib import sha256
import sys

def make(n):
    h=lcm(*range(1,n))
    # width exceeds log2 of the sum of coefficients of either unsigned side
    size=( (h*n*n*(2*n)**n).bit_length()+7)//8
    shift=8*size
    # u,v -> packed x-polynomial, y=1
    state={(0,0):(1,1,0,0)}
    for i in range(1,n):
        l,r=n-1-i,i-1
        def mul(z): return ((z*l)<<shift)+z*r
        c,e=h//(n-i),h//i
        nxt={}
        zero=(0,)*4
        for u in range(i+1):
            for v in range(i-u+1):
                q,d,t,z=state.get((u,v),zero)
                qu,du,tu,_=state.get((u-1,v),zero)
                _,dv,_,zv=state.get((u,v-1),zero)
                Q=mul(q)+l*qu
                D=mul(d)+r*dv+Q
                T=mul(t+(c+e)*d)+l*(tu+e*du)+c*r*dv
                Z=mul(z)+r*zv+T
                nxt[u,v]=(Q,D,T,Z)
        state=nxt
    digest=sha256()
    count=0
    for (u,v),(_,d,_,z) in state.items():
        a=((n-1)*h*d).to_bytes(size*(n-u-v),'little')
        b=z.to_bytes(len(a),'little')
        for j in range(0,len(a),size):
            val=int.from_bytes(a[j:j+size],'little')-int.from_bytes(b[j:j+size],'little')
            if val<0: raise ValueError((n,u,v,j//size))
            count+=val>0
            digest.update(f'{val}\n'.encode())
    return n,count,digest.hexdigest()
for n in range(3,int(sys.argv[1])+1):
    print(*make(n),flush=True)
