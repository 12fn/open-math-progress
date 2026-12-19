"""Independent exact and modular checks. No imports from the submitted checks."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from itertools import product

if not __debug__:
    raise SystemExit("Enable Python assertions")
root = Path(__file__).resolve().parent
cert = root.parent/'checks'

def partitions(n, lo=1):
    """All ordinary partitions in increasing order, with equality allowed."""
    if n==0:
        yield ()
    for s in range(lo, n+1):
        for rest in partitions(n-s,s):
            yield (s,)+rest

def direct(limit):
    # Select from ordinary partitions, without pruning based on the rules.
    lit,dist,odd = [],[],[]
    for n in range(limit+1):
        by_even = Counter()
        chosen = []
        d=o=0
        for part in partitions(n):
            d+=len(part)==len(set(part))
            o+=all(x%2 for x in part)
            evens = [x for x in part if not x%2]
            odds = [x for x in part if x%2]
            if len(evens)==len(set(evens)) and max(evens,default=0)<min(odds,default=n+1):
                by_even[max(evens,default=0)]+=1
                chosen.append(part)
        lit.append(len(chosen))
        if n in (0,12,20,22,42):
            row=[n,len(chosen)]+[by_even[b] for b in range(0,n+1,2)]
            assert row==literal_rows[n]
        if n==12:
            print("All valid partitions of 12:", chosen)
        dist.append(d)
        odd.append(o)
    assert odd==dist
    pair=[sum(dist[j]*dist[n-j] for j in range(n+1)) for n in range(limit+1)]
    return lit, pair

def literal(limit):
    # All-even and at-least-one-odd states. No reliance on parity of N.
    e=[1]+[0]*limit
    o=[0]*(limit+1)
    for s in range(1,limit+1):
        if s%2:
            for t in range(s, limit+1):
                o[t]+=e[t-s]+o[t-s]
        else:
            for t in range(limit,s-1,-1):
                e[t]+=e[t-s]
    return [x+y for x,y in zip(e,o)]

def odd_pairs(top):
    a=[1]+[0]*top
    for col in (0,1):
        for s in range(1,top+1,2):
            for j in range(s,top+1):
                a[j]+=a[j-s]
    return a

def direct_product(top):
    v=[1]+[0]*top
    for j in range(1,top+1):
        old=v[:]
        for i in range(j,top+1):
            v[i]+=2*old[i-j] + (old[i-2*j] if i>=2*j else 0)
    return v

def divisor_sum(top):
    sigma=[0]*(top+1)
    for d in range(1,top+1):
        for j in range(d,top+1,d):
            sigma[j]+=d
    return sigma

def eta_unit(u,v,top):
    # Integer coefficients after stripping the leading power of q.
    # Use q*d(log(E(q)^u E(q^2)^v))/dq, separately from the EO counts.
    sigma=divisor_sum(top)
    scale=[-u*sigma[j]-(2*v*sigma[j//2] if j%2==0 else 0) for j in range(top+1)]
    a=[1]
    for n in range(1,top+1):
        val,rem=divmod(sum(a[n-i]*scale[i] for i in range(1,n+1)),n)
        assert rem==0
        a.append(val)
    return a

def divs(n):
    return [d for d in range(1,n+1) if n%d==0]

def phi(n):
    return sum(gcd(j,n)==1 for j in range(1,n+1))

def eta_orders(N,r):
    assert all(N%d==0 for d in r)
    assert sum(d*v for d,v in r.items())%24==0
    assert sum((N//d)*v for d,v in r.items())%24==0
    assert sum(r.values())%4==0
    s=Fraction(1)
    for d,v in r.items():
        s*=Fraction(d)**v
    assert all(isqrt(x)**2==x for x in (s.numerator,s.denominator))
    out={}
    for c in divs(N):
        w=sum(Fraction(gcd(c,d)**2*v,d) for d,v in r.items())
        order=Fraction(N,24*gcd(c,N//c)*c)*w
        assert order.denominator==1
        out[c]=int(order)
    return out

def check_orders():
    assert eta_orders(2,{1:744,2:-360})=={1:47,2:1}
    assert eta_orders(2,{1:-8,2:16})=={1:0,2:1}
    for m in (7,11):
        for j in range(m,49,12):
            u,v=64-2*j,2*j-32
            assert eta_orders(2,{1:12*u,2:12*v})=={1:48-j,2:j}
            eta_orders(2,{1:u-62*m,2:v+30*m})
    for h in (32,1024):
        orders=eta_orders(288,{12:2*h-2,24:2-h})
        assert min(orders.values())>0
        total=sum(phi(gcd(c,288//c))*v for c,v in orders.items())
        assert total==48*(h//2)
        print("Level 288 weight",h//2,"orders by denominator",orders,"weighted sum",total)

def bezout(a,b):
    if b==0:
        assert a==1
        return 1,0
    x,y=bezout(b,a%b)
    return y,x-(a//b)*y

def mul(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def triangularize(M,m):
    a,b,c,d=M
    x=gcd(a,c)
    z=m//x
    alpha,gamma=a//x,c//x
    v,w=bezout(alpha,gamma)
    y=12*((v*b+w*d)*pow(12,-1,z)%z)
    beta=(b-alpha*y)//z
    delta=(d-gamma*y)//z
    A=(alpha,beta,gamma,delta)
    B=(x,y,0,z)
    assert mul(A,B)==M and alpha*delta-beta*gamma==1
    return A,B

def permutations():
    count=0
    for m in range(1,769):
        if gcd(6,m)!=1: continue
        reps={(m//d,12*b,0,d) for d in divs(m) for b in range(d)}
        for g,inv in [((1,1,0,1),(1,-m,0,1)),((1,0,2,1),(1,0,-2*m,1))]:
            targets=set()
            for M in reps:
                A,B=triangularize(mul(M,g),m)
                targets.add(B)
                _,b,c,_=mul(A,inv)
                assert b%12==c%24==0
                count+=1
            assert targets==reps
    print("T,U decompositions, permutation and subgroup checks:",count)

def shifted(vals,n):
    return vals[n//12] if n%12==1 else 0

def hecke(vals,m,n):
    g=gcd(m,n)
    return sum(d**15*shifted(vals,m*n//(d*d)) for d in divs(g))

def prime_recursion(vals,m,n):
    # Compute T_m modulo 64 using T_p on q-expansions and the prime-power
    # Hecke product recursion. This uses no sum over common divisors.
    if m==1:
        return shifted(vals,n)
    p=factor[m]
    t=m//p
    x=prime_recursion(vals,t,p*n)
    if n%p==0:
        x+=pow(p,15,64)*prime_recursion(vals,t,n//p)
    if t%p==0:
        x-=pow(p,15,64)*prime_recursion(vals,t//p,n)
    return x%64

def large_box(vals):
    rows=[m for m in range(1,769) if m%12 in (7,11)]
    assert len(rows)==128
    for m,n in product(rows,range(1,769)):
        assert prime_recursion(vals,m,n)==0, (m,n)
    print("All 128 x 768 large entries vanish by prime recursion.")

def small_box(vals):
    lines=['A %d %d'%(n,vals[n]) for n in range(193)]
    rows=[m for m in range(1,49) if m%12 in (7,11)]
    for m,n in product(rows,range(1,49)):
        x=hecke(vals,m,n)
        assert x%64==0
        if n%12==m%12:
            lines.append('C %d %d %d'%(m,n,x))
            if n!=m:
                assert gcd(m,n)==1 and shifted(vals,m*n)%64==0
            else:
                a,b=shifted(vals,m*m),m**15
                print("Diagonal",m,a%64,(x-a-b)%64,b%64)
        else:
            assert x==0
    assert lines==(cert/'small.txt').read_text().splitlines()
    print("193 exact A and 32 exact C match. All 8 x 48 entries pass.")
    # Negative controls for overly inclusive prime classes and modulus.
    assert vals[7]%64==32 and hecke(vals,7,7)%128==64
    for p in range(3,64,4):
        assert (p**15+p*p+3*p+3)%64==0

def expansion(A,high_m,high_n):
    b=eta_unit(62,-30,len(A)-1)
    assert all((u-v)%64==0 for u,v in zip(A,b))
    print("Exact eta lift agrees mod 64 for",len(A),"unshifted coefficients.")
    basis={}
    for j in range(1,49):
        if j%12 not in (7,11):continue
        a=eta_unit(64-2*j,2*j-32,(high_n-j)//12)
        basis[j]=[a[(n-j)//12] if n>=j and (n-j)%12==0 else 0
                  for n in range(high_n+1)]
    checked=0
    for m in range(1,high_m+1):
        if m%12 not in (7,11): continue
        rem=[0]+[hecke(b,m,n) for n in range(1,high_n+1)]
        for j in range(m%12,49,12):
            multiple=rem[j]
            assert multiple%64==0
            rem=[r-multiple*y for r,y in zip(rem,basis[j])]
        assert not any(rem),m
        checked+=1
    print("Exact interpolation through column",high_n,"for all",checked,"relevant m through",high_m)

literal_rows={r[0]:r for r in [list(map(int,ln.split())) for ln in
                               (cert/'literal.txt').read_text().splitlines()]}
factor={m:min(divs(m)[1:]) for m in range(2,769)}
def main():
    L,pair=direct(42)
    exact=literal(512)
    assert L==exact[:43]
    high_m,high_n=215,240
    A=odd_pairs(high_m*high_n//12)
    assert pair==A[:43] and direct_product(256)==A[:257]
    print("N=0..23 literal:",L[:24])
    print("t=0..11 pairs:",A[:12])
    print("First mismatching even N:",next(n for n in range(0,43,2) if L[n]!=A[n//2]))
    for n in (0,8,12,20,22,42):
        print("N",n,"L",L[n],"A",A[n//2])
    assert L[42]%16==8 and L[22]%64==54 and L[20]%64==23 and 157*L[0]%64==29
    vals=[tuple(map(int,x.split())) for x in (root/'counts.txt').read_text().splitlines()]
    assert vals[:257]==[(i,exact[2*i]%64,A[i]%64) for i in range(257)]
    print("Exact cross-check of sweep through N=512 passed.")
    check_orders()
    permutations()
    small_box(A)
    large=(cert/'large.bin').read_bytes()
    assert len(large)==49153 and large[:len(A)]==bytes(v%64 for v in A)
    large_box(large)
    expansion(A,high_m,high_n)
    print("PASS")
if __name__=='__main__':
    main()
