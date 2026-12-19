"""Independent integer interval audit of sections 9 and 11. Run without -O."""
from math import gcd
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
# Parameters from the tables under review, transcribed as data.
four = {1:23,3:9,7:1,9:7,11:13,13:-1,17:11,19:-3}
eight = """1 23,43 63 3,23 -17
3 9 -11 9 29
7 41 21 1,21 21
9 7,47 27 -13,7 47
11 13 -7,13 33 13
13 39 19 19 19
17 11 -9,11 51 31
19 -3 17 -3 17
21 43 23 3 3
23 9 -11 -11,9 9
27 41 -19 1 1
29 7 27 7 -13
31 -7 -7 -7 13
33 -1 19 -1,19 -21
37 -9 -9 -9 11
39 -3 17 -3,17 17"""
cases4 = [(80,16,3),(80,48,2),(89,-48,3),(87,112,3),(85,-48,3),(83,112,3),(80,16,1)]
hand4 = [(80,16,0),(80,16,2),(88,16,0),(88,16,2),(84,16,1)]
cases8 = [(320,b,mu) for b in (32,96) for mu in range(4)] + [
 (320,288,2),(332,224,0),(336,32,2),(340,-96,0),(341,288,2),
 (348,224,0),(352,32,1),(352,32,2),(352,416,1),(356,-96,0)]
def inputs(a):
    if a==4:
        return {(q,mu):[(27 if q==9 else -9) if mu==2 and q in (9,17) else h]
                for q,h in four.items() for mu in range(4)}
    return {(int(words[0]),mu):list(map(int,word.split(',')))
            for words in map(str.split,eight.splitlines()) for mu,word in enumerate(words[1:])}

def ord2(x):
    if not x:return 100
    return (x&-x).bit_length()-1

# Enumerate by twice m', not by m. D below is scaled by L, r is twice rho.
def events(a,k,l):
    L=5*a
    T=2**k
    for v in range(max(0,6*T//L-12), min(2*T+1,6*T//L+13)):
        D=3*T-L*v//2
        if abs(D)>a*L//2: continue
        assert 10*abs(D)>=L
        for r in ([0] if v%2 else ([-2,-1,1,2] if a==8 and l==2 else [-2,2])):
            m=v//2-(r>0)
            if 0<=m<T: yield m,v,D,r
def ends(m,f):
    step=2**f
    start=m-m%step
    return start,start+step

# Enumerate residue-compatible prefix extrema by suffix optimization:
# solve backward for the best completion of every partial congruence.
def short(a,Q,h):
    L=5*a
    M=30 if a==4 else 35
    best=F(0)
    b=(12*Q+h)//5
    for k in range(ord2(a),12 if a==4 else 15):
        T=2**k
        for l in range(4 if a==4 else 5):
            H=2**l
            for m,v,D,r in events(a,k,l):
                # L*a*T*theta = A + B*Delta/U
                A=3*a*T+5*D*H*T+(L*r//2-D)*a
                B=D*H*T
                if min(5*A,5*A+3*B)*1000>5005*L*a*T or max(5*A,5*A+3*B)*1000< -5*L*a*T:continue
                P=min(k,ord2(a)+1+ord2(v))
                W=(T*b//a-2*v*Q)%2**P
                t=P if a==8 else (1+ord2(W) if W else 0)
                W%=2**t
                mode=max if D>0 else min
                # Independently optimize slope (tail digit) and value at U_min.
                # They need not be attained by the same prefix.
                Jmin=2**(M-l-k)
                assert Jmin>=2**t
                @lru_cache(None)
                def complete(i,fmax,res):
                    if i==t:
                        e=mode(x for f in range(fmax+1) for x in ends(m,f))
                        return e,e*(Jmin-2**t)
                    options=[]
                    for f in range(fmax+1):
                        for x in ends(m,f):
                            if (res-x)%2:continue
                            pair=complete(i+1,f,((res-x)//2)%2**(t-i-1))
                            if pair:
                                options.append((pair[0],pair[1]+x*2**i))
                    return tuple(map(mode,zip(*options))) if options else None
                result=complete(0,k,W)
                if result:
                    e,total=result
                    slope=F(L*a*e-A,B)
                    assert slope<=0
                    best=max(best,F(a*(L*total-h*T),D)-F(A*2**M,B))
                complete.cache_clear()
    return best

def long(a,Q,h,mu,j,l):
    M=30 if a==4 else 35
    L=5*a
    J,H=2**j,2**l
    # smallest actually possible k for this j,l,mu
    k=M+(mu-M)%4-j-l
    T=2**k
    for m,v,D,r in events(a,k,l):
        P=ord2(a)+1+ord2(v)
        assert P<=(7 if a==4 else 9) and k-P>=8
        w2=-4*v*Q+(v+r)*J
        if w2%2:continue
        W=(w2//2)%2**P
        # Track 128*L*J*(theta-c) as y + off/T +/- err
        # Target = 128*J*D*H/a*nu + bias/T
        z=128*J*D*H//a
        bias=128*J*(L*r//2-D)
        lo,hi=sorted((25*z,28*z))  # in units 1/5
        # Use list of available ranks per digit. Order by INCREASING rank.
        digits=[]
        for rank in range(8):
            p=3*2**rank//L
            assert m//(T>>rank)==p
            digits.append([(128*(L*(p+i))//2**rank-384,0,0,0) for i in (0,1)])
        digits.append([(0,0,L,0)])
        for f in reversed(range(P)):
            digits.append([(0,128*(L*x-3*T),0,x%2**P) for x in ends(m,f)])
        # Prune using ranges of remaining digits,
        # the sign of the actual 1/T term, and all known binary digits.
        def search(i,first,y,off,err,res):
            if res%(1<<min(P,i)):return
            left=J-2**i
            bot=y-err-384*left
            top=y+err+(L*128-384)*left
            if 5*(bot*T+min(0,off-bias))>hi*T or 5*(top*T+max(0,off-bias))<lo*T:return
            if res:
                # A contribution at bit s must use a rank >= k-(s-i) by index s.
                # All subsequent digits therefore differ from c by at most
                # (2**(s-i)+5)/T, even when more leading bits cancel.
                s=ord2(res)
                early=min(J,2**s)-2**i
                cost=(left-early)*(2**(s-i)+5)*128*L
                if 5*((y-err-384*early)*T+min(0,off-bias-cost))>hi*T:return
                if 5*((y+err+(L*128-384)*early)*T+max(0,off-bias+cost))<lo*T:return
            if not left:
                if res:return
                A=F(y,z)
                B=F((off-bias)*H*J,z)
                E=F(err,abs(z))
                assert E==0,(a,Q,h,mu,A,B,E)
                if A==5 and B<=0: return  # n must exceed 5U
                if (A*2**M)%(4*a*a)==0:
                    if (B-4*a*Q)%(4*a*a) or (A*(T*J*H)+B-4*a*Q)%5:return
                yield A,B
                return
            # Merge exact duplicate transitions at this node by using
            # the least rank giving the transition.
            seen=set()
            for idx in range(first,len(digits)):
                for move in digits[idx]:
                    if move in seen:continue
                    seen.add(move)
                    dy,de,dr,sub=move
                    yield from search(i+1,idx,y+(dy<<i),off+(de<<i),err+(dr<<i),(res-(sub<<i))%2**P)
        yield from search(0,0,128*(-h-3),0,0,W)

def check(a):
    M=30 if a==4 else 35
    table=inputs(a)
    assert set(table)=={(q,u) for q in range(5*a) if gcd(q,5*a)==1 for u in range(4)}
    found=set()
    allforms=set()
    pairs=0
    lowmax={}
    for (q,u),row in sorted(table.items()):
        outputs=[]
        assert row
        for h in row:
            b,rem=divmod(12*q+h,5)
            assert not rem and b%2
            if a==8:assert -21<=h<=63 and (b-q)%8
            else:assert -9<=h<=27 and (h-3*q)%20==0
            if (q,h) not in lowmax:lowmax[q,h]=short(a,q,h)
            cap=lowmax[q,h]
            if a==4:assert cap<320
            formulas={(F(5),F(d)) for d in range(4*a*q,int(cap)+1,20*a*a)}
            for j in range(12 if a==4 else 15):
                for l in range(4 if a==4 else 5):
                    formulas.update(long(a,q,h,u,j,l))
            allforms.update(formulas)
            print("Q mu h maxDelta",q,u,h,cap,"forms",[(str(x),str(y)) for x,y in sorted(formulas)],flush=True)
            outputs.append(formulas)
        for left,right in combinations(outputs,2):
            for (x,y),(v,w) in product(left,right):
                if x==v:continue
                pairs+=1
                assert abs(x-v)*2**M>abs(y-w), (q,u,x,y,v,w)
        found.update((a*a*x,y,u) for x,y in set.intersection(*outputs))
    targets=set(cases4+hand4 if a==4 else cases8)
    print("a",a,"bound",max(lowmax.values()),"cases",len(found),"missing",targets-found,"extra",found-targets)
    print("before intersect",len(allforms),"pairs of different slopes across choices",pairs,
          "min gap",min(abs(x-v) for (x,y),(v,w) in combinations(allforms,2) if x!=v),
          "max offset",max(abs(y) for x,y in allforms),flush=True)
    assert found<=targets
if __name__=="__main__":
    check(4)
    check(8)
