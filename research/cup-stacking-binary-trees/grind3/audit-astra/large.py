"""Independent estimates and exact runs of the Section 3 construction.

The unit of computation is a run of identical bins. No floating arithmetic.
"""
from fractions import Fraction as F
from collections import Counter
from functools import cache
import random
from local import ROOT,dep,collect
from targets import template
from finite import mass,scale

W=65536
def level(w):
    assert w>=W
    if w<1048576:
        return 45
    if w<2**46:
        return 100
    return max(32770,4*(w-1).bit_length())

def inequalities():
    # T is smaller than J. Ratios T/w and T/w^2 are decreasing in each flat range.
    for lo,hi,L,s,C in [(W,2**20,45,12,8),(2**20,2**46,100,14,25)]:
        assert level(lo)==level(hi-1)==L
        T=2**L-2**(L-4)
        Q=2**(s+1)-2**(s-3)
        assert C*(2*L)**2<=lo and 30*hi**2<=T and 4000*Q*hi<=T
        print('L',L,'lower ratios w/P^2, H/w^2, H/(wQ)',F(lo,4*L**2),F(T,hi**2),F(T,hi*Q))
    # L=32770 or L=4n. The ratio 2^(n-1)/n^2 grows for n>=3.
    assert 100*32770**2<=2**46 and 1600*46**2<=2**45 and 2*3**2>4**2
    # H>=15w^4/16, H/Q>=sqrt(J)/2>=w^2/2 for s<=L/2.
    assert 15*(2**46)**2>=16*30 and 2**46>=8000
    assert 2*32770-4==W and 4*(32770-5)>=2*32770-4
    # Round k at a scale H/w; use 1/(2w-1) <= 1/w.
    eps=F(61,60*W)
    klo,khi=1-eps,1+eps
    a=klo/2-F(1,20)
    b=khi/2+F(1,20)
    assert klo>F(99,100) and khi<F(101,100) and a>F(44,100) and b<F(56,100)
    frac=F(3,4)+1/(15*4000*klo)
    assert frac<F(76,100) and (1-frac)*4000*klo>1
    assert klo*4000>3900 and a>khi/4 and 15*khi/W<F(15,16)
    lower=a*(1-F(1,W))-15*khi/W-F(1,16)-F(1,30*W)
    assert lower>F(37,100) and 8*lower/4>b and 25*lower/10>b
    assert W//2-17>W//4 and a*4000>2 and a/khi>F(1,10)
    print('n_j w/H bounds',a,b,'lower D/H',lower)
    for c in range(2,56):
        for l in range(1,min(6,c-1)+1):
            for d in range(l):
                assert 105-d>=100 and 105+c-2*d>=100 and c-d>=2
                assert 100<=105-4<=104 and 101-l>=4
    assert 2*32768-2<W<=2*32769-2 and 3*(56-2)>=56
    assert all(level(x)<=x//4 for x in (W,2**20,2**46))

def pack(P,u,source,dest):
    """Execute the prefix lemma. Sort small to large. Batch equal demands and
    use the quotient/remainder of their total to count both possible fills."""
    assert min(dest)>2*P*P and max(source)<=P and min(source)>0
    assert mass(source)==mass(dest)
    stock=source.copy()
    reserve=P*sum(dest.values())
    stock[u]-=reserve
    stock[u+1]-=reserve
    assert min(stock.values())>=0
    seq=sorted((a,n) for a,n in stock.items() if n)
    seen=Counter()
    eaten=Counter()
    def emit(d,c,vec):
        if not c:
            return
        error=d-mass(vec)-P*(2*u+1)
        assert abs(error)<P
        vec[u]+=P-error
        vec[u+1]+=P+error
        assert mass(vec)==d and min(vec.values())>=0
        seen[d]+=c
        for size,n in vec.items():
            eaten[size]+=n*c
    i=gap=0
    a,avail=seq[0]
    for d,q in dest.items():
        D=d-P*(2*u+1)
        assert D>0
        while q:
            # How many complete cuts still have quotients <= avail?
            z=min(q,((avail+1)*a-1-gap)//D)
            if z>0:
                used,gap=divmod(gap+z*D,a)
                base=D//a
                more=used-base*z
                assert 0<=more<=z and used<=avail
                emit(d,z-more,Counter({a:base}))
                emit(d,more,Counter({a:base+1}))
                avail-=used
                q-=z
            else:
                gap+=D
                vec=Counter()
                while gap>=a:
                    if avail==0:
                        i+=1
                        a,avail=seq[i]
                        continue
                    n=min(avail,gap//a)
                    vec[a]+=n
                    avail-=n
                    gap-=a*n
                emit(d,1,vec)
                q-=1
    assert gap==0 and i+1==len(seq) and avail==0
    assert eaten==source and seen==dest

@cache
def raw(key):
    return Counter(template(key)[0].values())

BANK={tuple(map(int,f.stem.split('_'))) for f in (ROOT/'bank').glob('*.gz')}
@cache
def primer(m,t,c):
    if m<7:
        return None
    if (m+c,m,t) in BANK:
        return raw((m+c,m,t))
    for d,code in [(7,-2),(4,-1)]:
        for s in range(7,m+1):
            key=m+c,s,code
            if key in BANK:
                smaller=primer(m-d,t,c)
                if smaller:
                    return smaller+scale(raw(key),1<<(m-s))

def nearest(H,w):
    return (4*H+(2*w-1))//(4*w-2)

@cache
def upper(L,t):
    assert 0<=t<=L
    m,c=L-5,L+1
    if L in (45,100):
        p=primer(m,t,c)
    else:
        v=m+c
        s=level(v)
        assert 4*s<=v<=4*m
        # The two children increase the sum of tails by one per split.
        branches=1<<(m-s)
        total_t=t+branches-1
        assert t+m-s<v-s
        J=1<<s
        k=nearest(J,v)
        count=branches*2*k
        n1=branches*2*(k*v-J)+branches-total_t
        p=Counter({v-1:n1,v:count-n1})
        assert min(p.values())>0
    assert mass(p)==(2<<m)-1+t and max(p)<=2*L-4
    return p

@cache
def donors(L):
    if L==45:
        data=[(12,raw((90,12,87,35)),88),(12,raw((89,12,88,35)),87)]
    elif L==100:
        data=[(14,raw((200,14,-1)),198),(13,raw((199,13,-1)),197)]
    else:
        data=[]
        for w in (2*L,2*L-1):
            s=level(w)
            p=band(w)
            data.append((s,p,w-1))
    s=max(item[0] for item in data)
    assert s<L and (L<=100 or 2*s<=L)
    Q=15<<(s-3)
    res=[]
    for h,p,u in data:
        vec=scale(p,1<<(s-h))
        assert mass(vec)==Q
        assert (4 if L==45 else 10)*min(vec[u],vec[u+1])>=sum(vec.values())
        res.append((vec,u))
    return Q,res

def path(L,N):
    # Return (inclusive first, exclusive last, collecting index) per interval.
    assert N>L
    cut=(N-L)//2
    ends=(0,N) if N<=3*L else (0,cut,N)
    pieces=[]
    for a,b in zip(ends,ends[1:]):
        i=b-a-L
        assert a<=i<b and i+L==b-a
        pieces.append((a,b,i))
    return pieces

def side(w,t):
    # t=None for a band, t=-1 for an incoming empty-tail right subtree.
    L=level(w)
    P=2*L
    J=1<<L
    T=J-J//16
    H=T if t is None else J
    delta=t or 0
    Q,data=donors(L)
    assert w>=(8 if L==45 else 25)*P**2 and H>=max(30*w*w,4000*w*Q)
    assert -1<=delta<w-L
    special=[]
    if t is None:
        top=Counter()
    elif t<L:
        top=upper(L,t+1)
    else:
        top=upper(L,0)
        special=[b-a for a,b,i in path(L,t+1)]
        assert max(special)<=w//2+1
    assert mass(top)+sum(special)==H+delta-T
    k=nearest(H,w)
    n=k*w-H-delta
    assert all(44*H<=v*100*w<=56*H for v in (n,k-n))
    q=((45*k+4*Q-1)//(4*Q))*(Q//15)
    b=k-q
    assert Q<=b<=min(n,k-n) and q*15<T
    # Alternate low and high admissible residues.
    x=(n*(w-1)-15*(n-b)-8*b)%Q
    if delta&1:
        x+=Q*((b-x)//Q)
    assert 0<=x<=b
    heights=[+Counter({w-6:x,w-7:b-x,w-15:k-n-b}),
             +Counter({w-10:x,w-9:b-x,w-16:n-b})]
    largest=sorted(heights[0],reverse=True)
    for a in special:
        d=next(d for d in largest if heights[0][d])
        heights[0][d]-=1
        heights[0][d-a]+=1
    free=T-15*q
    for j,bins in enumerate(heights):
        bins=+bins
        extras=Counter() if j else top
        D=mass(bins)-mass(extras)
        g,rem=divmod(D,Q)
        assert not rem and 100*D>=37*H
        vec,u=data[j]
        assert all(0<=P-j-a<=3 for a in vec)
        pack(P,u,scale(vec,g)+extras,bins)
        free-=D
    assert free==0
    return Counter({w:k-n,w-1:n})

@cache
def band(w):
    res=scale(side(w,None),2)
    assert min(res.values())*10>=sum(res.values())
    assert mass(res)==15<<(level(w)-3)
    return res

def tests():
    rng=random.Random(5477)
    # Exercise the endpoint and interior path recipe on every small interval.
    for n in range(1,101):
        for end in range(n):
            pos=dict.fromkeys(range(n),1)
            for x,y in collect(0,n-1,end):
                a=pos.pop(x)
                assert abs(y-x)==a
                pos[y]+=a
            assert pos=={end:n}
    for L in (45,100,32770,32772):
        for N in range(L+1,5*L+1):
            path(L,N)
    for L in (45,100):
        for t in range(L+1):
            upper(L,t)
    print('147 auxiliary populations checked')
    # P and P-1 straddle the 45/100 level change here.
    huge=1<<131072
    assert level(huge)==524288
    band(huge)
    c=huge-level(huge)
    assert mass(side(huge,-1))+mass(side(huge,c-1))==(2<<level(huge))+c-2
    print('w=2^131072 mixed donor levels and maximal tail OK')
    for w in [W,2**20-1,2**20,2**46-1,2**46,2**46+1,
              2**8192,2**8192+1,2**8193+55,2**10000+7]+[
              rng.randrange(lo,hi) for lo,hi in [(W,2**20),(2**20,2**46),(2**46,2**80)] for _ in range(3)]:
        L=level(w)
        band(w)
        left=side(w,-1)
        c=w-L
        tails=range(c) if w==W else sorted({0,1,L-1,L,L+1,3*L-2,3*L-1,3*L,3*L+1,c-2,c-1,
                                            *[rng.randrange(c) for i in range(6)]})
        for t in tails:
            right=side(w,t)
            assert mass(right)+mass(left)==(2<<L)-1+t
        print('w',w if w.bit_length()<100 else '2^%d+%d'%((w.bit_length()-1),w-(1<<(w.bit_length()-1))),
              'L',L,'export tails',len(tails),flush=True)

if __name__=='__main__':
    inequalities()
    tests()
    print('PASS')
