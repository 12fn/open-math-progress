"""Candidate two-type targets. Used only to search for examples."""
from fractions import Fraction as F
def target(a,b,m):
    N=a*b;q=N*(2*m+1)
    cen=b*(q+1)
    D=1 if m%2==0 else (m-b)&-(m-b)
    if a%D:return
    def gram(freq,X,delta):
        f=F(freq,a)
        L=X-f*delta
        if L.denominator!=1:return
        L=int(L)
        H=L+delta
        V=(2*m+1)*(q+1)-F(m-b,b)*X-L-H
        if V.denominator!=1 or V in (H,L):return
        V=int(V)
        atoms=[]
        for count,t,u in [(freq,H,L),(a-freq,L,H)]:
            p=b*(V+u)-m*t
            if p%2:return
            p//=2
            for size,total in [(b,p),(b*m,b*u-p),(b*m,b*V-p)]:
                atoms.append((F(total,size),size*count,total*count))
        k=s=0
        merit=q
        for _,n,z in sorted(atoms)[:-1]:
            k+=n;s+=z
            merit=min(merit,(s-k*(k+1)/2)/min(k,q-k))
            if merit<0:return
        return merit,freq,H,L,V
    options=[]
    if m==4*b-1:
        for freq in range(1,a//2):
            f=F(freq,a)
            for j in range(D*N//2):
                X=cen+b*N-F((2*j+1)*b,D)
                p0=F(N+1,2)+F((2*j+1)*m,D)
                ub=(p0-F(b*freq+1,2))*F(2*b,b+m)/(1-f)
                if ub<=0:continue
                for delta in range(int(ub),max(0,int(ub)-2*a-2),-1):
                    g=gram(freq,X,delta)
                    if g:options.append(g)
    else:
        for j in range(-D*N,D*N+1):
            if j%2!=(m%2) and m%2:continue
            X=cen+F(j*b,D)
            freq=int(a*(X%1)) if m%2 else a//2
            g=gram(freq,X,1 if m%2 else 2)
            if g:options.append(g)
    return max(options,default=None)
def cases(A,B):
    for a in range(2,A+1,2):
        for b in range(3,B+1,2):
            for m in range(max(b+1,(4*b-2)//3),4*b):
                if a==2 and m==4*b-1:continue
                if m%2 and a%((m-b)&-(m-b)):continue
                yield a,b,m
if __name__=='__main__':
    import sys
    for c in cases(*map(int,sys.argv[1:])):
        t=target(*c)
        if t is None: print('missing',*c,file=sys.stderr)
        else:print(*c,*t[1:])
