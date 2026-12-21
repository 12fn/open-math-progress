from fractions import Fraction
import sys

def optimize(w,m,k,t):
    t=1/t-3
    r=m%k
    z=[(float(t)/r if i<r else float(1-t)/(k-r)) for i in range(k)]
    C=[[0]*k for i in range(k)]
    for i in range(m):
        for j in range(m):
            C[i%k][j%k]+=w[i*m+j]+w[j*m+i]
    for it in range(2000):
        g=[sum(a*b for a,b in zip(row,z)) for row in C]
        best=(0,0,0,0)
        for i in range(k):
            if z[i]<=0:continue
            for j in range(k):
                if (i<r)!=(j<r) or g[j]>=g[i]:continue
                a=C[i][i]+C[j][j]-2*C[i][j]
                b=g[i]-g[j]
                y=z[i] if a<=0 else min(b/a,z[i])
                best=max(best,(y*(b-a*y*.5),i,j,y))
        improvement,i,j,y=best
        if not improvement or improvement<1e-6:break
        z[i]-=y
        z[j]+=y
    z=[max(1,round(y*1e12)) for y in z]
    value=sum(z[i]*z[j]*C[i][j] for i in range(k) for j in range(k))
    a=Fraction(sum(z),sum(z)*3+sum(z[:r]))
    print(float(a), value/2e24, it, [round(v/1e9,3) for v in z][:50],flush=True)
    return z

if __name__=='__main__':
    f=open(sys.argv[1])
    m,k,*_=map(int,next(f).split())
    w=list(map(int,f.read().split()))
    for t in sys.argv[2:]:
        optimize(w,m,k,Fraction(t))
