"""Re-evaluate all four finite mixed exclusion lists using geometrical
inverse segments. Work in the unscaled second-label coordinate."""
from fixed import generic
from cases import *
from math import gcd

def solve(p,D,r,c,d):
    upper=p!=7
    if upper:
        a,b,scale=55,56,10
    else:
        scale=1<<40
        a,b=5*scale,5*scale+1
    # Viewed as a function of nu, K+L*nu is inside [lo,hi] times den.
    # Endpoints are included at the low test, excluded at the high test.
    def close(K,L,den,lo,hi):
        y=K*scale+L*a
        z=K*scale+L*b
        if z<y:y,z=z,y
        if upper:
            if L:return y<hi*den*scale and z>lo*den*scale
            return lo*den<=K<=hi*den
        tol=den*(scale//65536)
        return y<=hi*den*scale+tol and z>=lo*den*scale-tol
    result=set()
    def check(m,u,v,w):
        z=t*r*v-D*(v*m+w)
        if z%p or z%(v&-v):return
        h=v//(v&-v)
        if gcd(z//p,h)>1:return
        P=(z&-z)//(v&-v) if z else 1<<45
        lo=m-m%P
        if not close((v*m+u)*p*d,(c*t*v-d*(m*v+w))*t*H,p*d*v,lo,lo+P):return
        # Directly enumerate residues of nu.
        for x in range(h):
            if gcd(x,h)==1 and ((z//p)*x*t*H+D*u)%h==0: result.add((h,x))

    for ell in range(21):
        H=1<<ell
        for k in range(21-ell):
            t=1<<k
            if b*t*H<p*scale:continue
            bound=2*t+2 if 5*t*H>=2*p else 40*t
            direct=b*t*H>2*p*scale
            rays=set()
            if ell<=8:
                for s in range(1,ell+1):
                    factor=t*(H>>s)
                    for i,o,u,v,w in generic[s]:
                        if i*factor*a>2*p*scale:break
                        if o*factor*b<2*p*scale:continue
                        if not w:
                            if 0<-u<v and p%(v//(v&-v))==0:rays.add((u,v))
                            continue
                        # Reversing amount in [0,x] or [0,n-x].
                        if max(w*a,w*b)*t*H<u*p*scale:continue
                        if upper:
                            if min(w*a,w*b)*t*H>(u+v)*p*scale:continue
                        elif min((w-v)*a,(w-v)*b)*t*H>(u-v)*p*scale:continue
                        for m in range(bound+1):
                            check(m,u,v,w);check(m,v-u,v,v-w)
            for m in range(bound+1):
                check(m,1,2,1)
                for flip in (0,1):
                    center=m+flip
                    z=t*r-D*center
                    P=(z&-z) if z else 1<<45
                    lo=m-m%P
                    if not close(center*p*d,(t*c-center*d)*t*H,p*d,lo-1,lo+P+1):continue
                    assert H<=256
                    if direct:check(m,2 if flip else -1,1,flip)
                    for u,v in rays:check(m,v-u if flip else u,v,v*flip)
    return sorted(result)

if __name__=='__main__':
    rows=table('mixed.txt')
    assert rows==[(7,8,3,2,11),(7,16,17,49,61),(3,4,3,6,11),(5,16,7,4,11)]
    expected=[[(7,b) for b in range(1,7) if b!=i] for i in [2,6]]+[[(3,2)],[(3,1),(5,2)]]
    for row,wanted in zip(rows,expected):
        bans=solve(*row)
        print(row,bans,flush=True)
        assert bans==wanted
