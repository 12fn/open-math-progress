"""Second derivation of candidate collision congruences, using inverse
endpoints, Python integers and two corner tests in the (nu,1/T) rectangle.
Works for the valuation-ten and affine tables. Optional chain data too.
"""
from cases import *
from struct import iter_unpack
from math import gcd
import sys

def ord2(x):return (x&-x).bit_length()-1
def bank():
    raw=defaultdict(set)
    with open('full.bin','rb') as f:
        for s,i,o,u,v,w in iter_unpack('=6i',f.read()):
            if s<=11 and i<=204:raw[s].add((i,o,u,v,w))
    zero=defaultdict(set)
    for s,rows in raw.items():
        for i,o,u,v,w in rows:
            if not i:
                assert w==0
                zero[s,v>>ord2(v)].add((i,o,u,v,w))
        raw[s]=sorted(rows)
    return raw,zero

def exclusions(key,e,banks,chain=None):
    A,a,r,c,p=key
    affine=e>10 and A>0
    periodic=affine or chain is not None
    depth=11
    if chain:
        B,q=chain
        scale=B; lo=hi=q
        if B==2**37:
            depth=10;scale=10000;lo=50105;hi=50106
        elif B>=1<<42:
            scale=1<<37;lo=q*scale//B;hi=lo+1
    elif affine:
        scale=10000;lo=(53183 if A==5446 else 2500*A);hi=lo+1
    else:
        scale=1;lo=hi=5
    if periodic:
        d=c
        assert 0<r<d<=2**22 and not p
        r,c=divmod(a*r,d)
        r=-r
        start=20 if affine else max(9,ord2(d))
        period=next(i for i in range(1,11) if not ((2**i-1)<<start)%d)
        last=start+period
    else:
        d=a<<p
        assert a>=7 and 0<=p<=19 and 0<=r<a and c%a
        if e==10:assert c*(13 if A<1000 else 1)%a
        start=last=43
    assert 3<=a<=511 and a%2 and 0<2*c<=d
    bans=set()
    raw,zero=banks
    for k in range(last):
        tail=k>=start
        T=1<<k
        for l in range(depth+2):
            H=1<<l
            if hi*T*H<=a*scale: continue
            for C,R in [(c,r),(d-c,1-r)]:
                center,rem=divmod(T*C,d)
                # All small-label events require |Tc/d-m| <= 2a/(5H).
                # Pair events require |Tc/d-m-1/2| <= a/(5H).
                rad=2*a//(5*H)+2
                low=center-rad;up=center+rad
                if not tail:low=max(0,low);up=min(T-1,up)
                for m in range(low,up+1):
                    r0=(T*R-m)%a
                    x=rem+(center-m)*d
                    pair=(2*r0-1)%a==0
                    if abs(x)*5*H>2*a*d and not pair:continue
                    if not l and r0 and not pair:continue
                    def match(u,v,w,width=0):
                        # lower and upper possible values of theta*T.
                        L=0;right=T;mult=1;error=0
                        if not periodic:
                            z=(e-1 if w else e+ord2(m) if k>=11 and m else k)
                            if z<k:
                                L=m>>z<<z;right=L+(1<<z)
                        if affine and k<20 and l<12 and not width and v*m+w:
                            t=e+ord2(v*m+w)
                            j=40+e-l-k;z=t-ord2(v)
                            if t<j and z<k:
                                if z<0:return False
                                L=m>>z<<z;right=L+(1<<z)
                                mult=1<<j;error=T<<z
                        slope=(v*x-w*d)*H
                        den=d*a*scale
                        lowterm=min(slope*lo,slope*hi)
                        highterm=max(slope*lo,slope*hi)
                        a0=(u+(m-right)*v)*den+lowterm*T
                        a1=(u+width+(m-L)*v)*den+highterm*T
                        if a0*mult>error*v*den and (not tail or lowterm>(d-C)*a*scale*v):return False
                        if a1*mult< -error*v*den and (not tail or highterm< -C*a*scale*v):return False
                        return True
                    assert not(pair and match(1,2,1)),(key,k,l,m,'other tie')
                    if not match(-1,1,0,1):continue
                    assert l<=depth,(key,k,l,m,'cutoff')
                    assert not (not r0 and hi*T*H>=2*a*scale and match(-1,1,0)),(key,k,l,m,'direct')
                    for s in range(1,l+1):
                        factor=T<<(l-s)
                        # If lower endpoint is 0, w=0. The gcd test forces
                        # odd(v)=denominator of r0/a in lowest terms.
                        stop=(2*a*scale-int(not chain))//(lo*factor)
                        rows=raw[s] if stop else zero[s,a//gcd(a,r0)]
                        for i,o,u,v,w in rows:
                            if i>stop:break
                            if o*hi*factor<2*a*scale:continue
                            z,y=divmod(w-v*r0,a)
                            if y:continue
                            h=v>>ord2(v)
                            if gcd(z,h)>1:continue
                            if not match(u,v,w):continue
                            b=u*pow(z*T*H,-1,h)%h
                            if not chain and gcd(b,h)>1:continue
                            assert h!=1,(key,k,l,m,'unconditional')
                            initial=b
                            while True:
                                if chain:assert (q-B*b)%h
                                bans.add((h,b))
                                if not tail:break
                                b=b*pow(2,-period,h)%h
                                if b==initial:break
    return sorted(bans)

def main():
    banks=bank()
    for e,name in [(10,'ten.txt'),(11,'affine.txt'),(12,'affine12.txt')]:
        with open('bans%d'%e,'w') as out:
            for i,row in enumerate(table(name),1):
                result=exclusions(row,e,banks)
                print(*row,*(c for pair in result for c in pair),file=out)
                if i%200==0: print(e,i,flush=True)
            print(e,i,'complete',flush=True)
    if 'chains' in sys.argv:
        names=['b%d.txt'%k for k in range(38,42)]+['upper.txt']
        for name in ['gap']+names:
            data=table(name) if name!='gap' else [(2**37,688650664411,163,28195,114688)]
            for B,q,a,p,d in data:
                exclusions((0,a,p,d,0),0,banks,(B,q))
            print(name,len(data),'complete',flush=True)
if __name__=='__main__':main()
