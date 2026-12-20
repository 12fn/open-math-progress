"""Independent finite hypotheses of Sections 2, 5-9, 11, 12.
The submitted ranks.py functions and PATCH are used as table data only.
"""
from graph import sums,records,ROOT
from recheck import candidate,table,grid,direct
import sys
from collections import Counter
from itertools import chain,islice,accumulate,combinations
from math import lcm
from fractions import Fraction

def ints(A):
    assert all(type(x) is int for x in A)
def perm(A,n):
    A=list(A)
    ints(A)
    assert sorted(A)==list(range(n))
def pieces(A,n):
    assert len(A)%n==0
    return [A[j:j+n] for j in range(0,len(A),n)]
def flat(A):
    return list(chain.from_iterable(A))
def dyadic(x):
    d=1
    while x%2==0:d*=2;x//=2
    return d
def ranks_check():
    sys.path.insert(0,str(ROOT))
    import ranks
    for d,rows in [(4,ranks.four(0,0,0)),(8,ranks.base8()),(16,ranks.base16()),
                   (0,islice(ranks.split(8),8))]:
        rows=list(rows)
        assert len(rows)==(d or 8)
        for row in rows:
            assert len(row)==3
            a,b,c=map(sum,zip(*row))
            assert b==c and a+b==3*((d or 24)-1)
            for i,j,k in row:assert abs(i+j-2*k)==3
        for pos in range(3):
            if d:
                for band in zip(*rows):perm([x[pos] for x in band],d)
            else:perm([x[pos] for x in flat(rows)],24)
    # All listed endpoints and lengths are affine in t on each branch.
    # Two evaluations suffice for identities, provided t-1 >= 0.
    for t in [1,2]:
        for r in (1,3):
            n=4*t+r
            runs=ranks.runs(n)
            if r==1:
                src=[0,8,1,2,9,3,4,5,6,7]
                dst=[1,9,0,5,8,6,3,2,7,4]
                orders=[[0,8,2],[3,4],[1,6],[7,9,5]]
            else:
                src=[0,4,1,5,6,8,7,13,2,11,3,12,10,9]
                dst=[(j+7)%14 for j in src]
                orders=[[3,0,5],[1,6,2,4],[10,7,12],[8,13,9,11]]
            for slot,order in enumerate([src,dst]):
                end=0
                for j in order:
                    assert runs[j][slot]==end
                    end+=runs[j][2]
                assert end==2*n
            for h,order in enumerate(orders):
                first=2+h%2
                for j in order:
                    x,y,k=runs[j]
                    assert (y-x)*(1 if h<2 else -1)-k+1==first
                    first+=2*k
                assert first==n+3-h%2
    for n in [3,5,7,9,11,101,103,10001,10003]:
        pairs=[(x+i,y+k-1-i) for x,y,k in ranks.runs(n) for i in range(k)]
        for L in zip(*pairs):perm(L,2*n)
        assert sorted(y-x for x,y in pairs)==list(range(-n-1,-1))+list(range(2,n+2))
    for a in [8,32,64,96,160,224]:
        base=list(islice(ranks.split(a),8))
        outside=set(range(6))|set(range(3*a-6,3*a))|set(range(3*a//2-6,3*a//2+6))
        for X in zip(*flat(base)):assert set(X)==outside
        for row in base:
            assert sum(x+y for x,y,z in row)==3*(3*a-1) and sum(y-z for x,y,z in row)==0
    from lifting import PATCH
    for t in [5,6]:
        assert len(PATCH[t])==2*t
        for u in [0,1]:
            trip=[(i,j,z) for s,i,j,z in PATCH[t] if u==s]
            perm([i for i,j,z in trip],t)
            perm([j if j>=0 else ~j for i,j,z in trip],t)
            assert all(abs(2*(i+j-z)+1)==2*t+1 for i,j,z in trip)
        assert {z for _,_,_,z in PATCH[t]}==set(range(3*t+1))-set(range(t,3*t+1,2))
        for r in range(19,402,2):
            body=[(i,r+i,2*r-1-2*i+t) for i in range(t,r-t)]
            assert max(2*r-1-z for x,y,z in body)==2*r-2-3*t
            patch=[(r+j,i,2*r-1-z) if s else (i,r+j,2*r-1-z) for s,i,j,z in PATCH[t]]
            for L in zip(*(body+patch)):perm(list(L)+[2*r-1-x for x in L],2*r)
            for row in body+patch:assert abs(2*sum(row)-3*(2*r-1))==2*t+1
    print('Section 2 base tables, tilings, displacement intervals and Section 6 PATCH passed')

def even_tables():
    for name in ['groups','end']:
        keys=set()
        for h,y,r,seq in records(name):
            perm(seq,2*h*r)
            assert (h,y,r) not in keys
            keys.add((h,y,r))
            for i,p in enumerate(pieces(seq,h)):
                assert 2*sum(p)-h*(len(seq)-1)==(-1)**i*y
        if name=='groups':groups=keys
        else:assert keys=={(3,y,r) for y in (11,13) for r in range(3,19,2)}
    tunes={}
    for n,d,arr in records('tunes'):
        N=2*n
        assert (n,d) not in tunes and len(arr)==5
        Y,*P=arr
        ints(Y)
        perm([min(x,2*N-1-x) for x in Y],N)
        for p in P:perm(p,N)
        assert set(map(sum,zip(*arr)))=={3*N-(d+5)//2}
        last=-2
        count=0
        for x in sorted(Y):
            if x==last+1:count+=1;last=-2
            else:last=x
        tunes[n,d]=count
    needG=set()
    needT=set()
    needL=set()
    for b in range(3,32,2):
        for m in range(b+1,4*b,2):
            if 3*m<4*b-4:continue
            J=(m*(3*m+4-4*b) if m<2*b else (m+1)*(4*b-1-m)-1)//2
            reachable=1
            for x in range(3,2*m,2):reachable|=reachable<<x
            assert bool((reachable>>J)&1)==((b,m)!=(5,6))
            if b<=7:
                for a in range(2,17,2):
                    A=2 if a%4 else 8 if (b,m)==(3,10) and a%8==0 else 4
                    if A==2 and b==3 and m>=8:continue
                    needL.add((A,b,m,int(a%(2*A)==0)))
                continue
            if b>29:continue
            d=abs(m+1-2*b)
            for r in [1,2,3,4]:
                n=r*b
                if n<d*(2-n%2):
                    assert r<=2 and tunes[n,d]>=r
                    needT.add((n,d))
            T=(m-6)//2
            x=-(b+m)  # twice the required matching group sum
            hys={(b,-x)}
            prev=0
            for j in range(1,m-5):
                acc=2*((j//2*((b+5)//2)+T//2)//T)
                marks=acc-prev
                assert marks in [0,2,4,6] and (not j%2 or marks==0)
                hys.add((b-marks,abs(x+2*(j+prev)+marks)))
                prev=acc
            assert prev==b+5
            for h,y in hys:
                k=(y-1)//2
                assert h>=3 and 1<=y<=h*h and y%2 and (h>3 or y==1)
                if k==0:continue
                if h==5:assert k<=8
                else:assert k<=56*(h-5)
                for r in range(2,57):
                    if (r%k>r//k if h==5 else r*(h-5)<k):needG.add((h,y,r))
    assert needG==groups and needT==set(tunes)
    print('Groups, tuning, end permutations',len(groups),len(tunes),len(keys))
    lift=list(records('lift'));red=list(records('reduced'))
    assert Counter(tuple(x[:4]) for x in lift)==Counter(needL)
    assert sorted(m for m,_ in red)==[8,10]
    for A,b,m,e,Z in lift+[[2,3,m,0,z] for m,z in red]:
        n=A*b
        M=len(Z)//(2*n)
        assert M==(6 if A==2 and b==3 and m>=8 else m)
        B=pieces(Z,n)
        assert len(B)==2*M+1
        perm(B[1]+B[2],2*n)
        for X in [B[0]]+B[3:]:perm(X,n)
        if e:
            for j in [0,3,4]:
                for i in (0,1):
                    old=B[j][i::b]
                    new=[v+(-1)**(c//2+(j!=0))*(n//2) for c,v in enumerate(old)]
                    assert sorted(old)==sorted(new)
        if (b,m)==(5,6):
            rot=[-5,5,-9,-11]
            V=[[-7,7,9,11],[7,-7,9,11],[7,-7,11,9],[9,11,-7,7],[9,11,7,-7]]
            U=[(rot*2)[i:i+4] for i in range(5)]
            assert [sum(r) for r in U]==[-20]*5
            for i in range(5):assert sorted(V[i])==sorted(V[0])
            assert all(sum(col)==0 for col in zip(*(V+U)))
            order=[[0,1,2,3,4]+flat([[5+2*rot.index(u),6+2*V[0].index(v)] for u,v in zip(U[i],V[i])]) for i in range(b)]
        else:order=[range(2*M+1)]*b
        dev=[[2*B[j][p]+1-(2*n if j in (1,2) else n) for j in order[p%b]] for p in range(n)]
        d=abs(m+1-2*b)
        for c,rows in enumerate(pieces(dev,b)):
            s=(-1)**c
            u,v,x=sums(rows)
            assert u==[-d-2*s]*b and v==[d]*b
            want=[2*s]*M
            want[1]+=2*n*e*(-1)**(c//2)
            assert x==want
    print('Checked all',len(lift),'lift and',len(red),'reduced arrays')

def evalslots(L,b,m):
    # A list of one value per template slot, component and column major.
    return [flat(sums(list(zip(*pieces(X,b))))) for X in pieces(L,b*(1+2*m))]

def affine(b,m,A,e,W,G,R,kind,S=None):
    p=b*(1+2*m)
    assert A%2==0 and e in [0,1] and len(G)==len(R)==A*p==sum(W)
    for x in [G,R,W]:ints(x)
    off=[0]+list(accumulate(W))
    assert all(0<=g<len(W) and -W[g]<x<W[g] and (W[g]+x)%2 for g,x in zip(G,R))
    perm([off[g]+(W[g]+x-1)//2 for g,x in zip(G,R)],A*p)
    lead=evalslots([off[g]+off[g+1] for g in G],b,m)
    tail=evalslots([x+1 for x in R],b,m)
    n=W[0]
    if kind=='widths':
        assert (A,e)==(8,0) and set(W)=={8,24}
        assert len(S)==48*A and set(S)=={-1,1}
        for gs in pieces(G,p):assert [W[g] for g in gs[:21]]==[24]*3+[8]*18
        signs=flat([[0]*21+s for s in pieces(S,48)])
        assert not any(flat(evalslots([w*W[g] for w,g in zip(signs,G)],b,m)))
    else:
        for j in range(3):
            for i in [0,1]:
                start=j*b+i
                base=list(zip(G[start::p],R[start::p]))
                after=[(g,x+(-1)**(c+(j>0))*e*2*((n+i)//2)) for c,(g,x) in enumerate(base)]
                assert sorted(base)==sorted(after)
        for c,row in enumerate(tail):row[2*b]-=2*n*e*(-1)**c
    C=set()
    for c in range(A):
        vals=list(zip(lead[c],tail[c]))
        if kind=='mixed' and m<2*b:
            vals=[(2*d*A*p-x,2*d-y) for (x,y),d in zip(vals,[m+1]*(2*b)+[2*b]*m)]
        if kind=='widths':
            L,H,V=(3312,6),(3504,12),(9680,10)
            assert vals==[H if c else L]*b+[V]*b+[L if c else H]*m
        if kind=='slab':
            k=b//A;z=k+int(c<b%A)
            U=(2*b*A*p,2*(b-2*k-1+z))
            V=(2*(m+1-b)*A*p,2*(m+1-b+(m-b)//A+2*k+1))
            T=(2*b*A*p,2*(b-z))
            assert vals==[U]*b+[V]*b+[T]*m
        C.update(vals)
        assert len(set(vals[2*b:]))==1
        assert all(len({vals[i],vals[b+i],vals[-1]})==3 for i in range(b))
    assert len(C)==3
    for (x,y),(u,v) in combinations(C,2):
        if x!=u:
            root=Fraction(v-y,x-u)
            assert root<=0 or root.denominator!=1 or root.numerator%2==e
def odd_tables(found):
    inside={(b,m) for b in range(3,26,2) for m in range(b+2,4*b-2,2) if candidate(dyadic(m-b),b,m)}
    exceptions={(9,11),(15,19),(21,27)}
    slab=Counter()
    mixed=Counter()
    for b,m,d,e,(G,R) in records('slab'):
        assert d==dyadic(m-b) and len(G)==b*(2*m+1)
        H=b*(2*b-m-1)//2
        assert evalslots(G,b,m)==[[H]*b+[-H]*b+[0]*m]
        affine(b,m,d,e,[d*(2*m+1)]*b,[x+b//2 for x in G]*d,R,'slab')
        slab[b,m,d,e]+=1
    assert slab==Counter((b,m,dyadic(m-b),e) for b,m in inside-exceptions for e in [0,1])
    for b,m,A,L,e,G,R in records('mixed'):
        assert candidate(A*(1+e),b,m)
        affine(b,m,A,e,[A*b*(1+2*m)//L]*L,G,R,'mixed')
        mixed[b,m,A,e]+=1
    assert Counter({k:v for k,v in mixed.items() if k[1]<4*k[0]-1})==Counter((b,m,dyadic(m-b),e) for b,m in exceptions for e in [0,1])
    (row,)=records('widths')
    A,e,W,G,R,S=row
    affine(3,11,A,e,W,G,R,'widths',S)
    assert len(slab)==432 and len(mixed)==40 and sum(mixed.values())==40
    print('Slab, mixed, widths',len(slab),len(mixed),1,'interior pairs',len(inside))
    def eligible(a,b,m,keys):
        return any((b,m)==(B,M) and a%(2*A)==A*(1-e) for B,M,A,e in keys)
    for a,b,m in grid(32,25):
        assert not m%2 or (a,b,m) in found or eligible(a,b,m,slab+mixed)
    for b in range(3,26,2):
        m=4*b-1
        base=[A for B,M,A,e in mixed if B==b and M==m]
        period=2*lcm(*base,dyadic(m-b),8 if b==3 else 1)
        for a in range(2,130+period,2):
            can=(a,b,m) in found or (b==3 and a%16==8) or eligible(a,b,m,mixed)
            assert can==(table(a,b,m)==3)
    print('Checked boundary rules through a full period after the finite exceptions')
    for b,m in exceptions:
        print('Index obstruction',b,m,b*b*(2*b-m-1)//2,(2*m+1)*(b*b-1)//8)
def bound():
    seen=set()
    for a,b,L,H,V in records('bound'):
        m=4*b-1;q=a*b*(2*m+1)
        ints([a,b,L,H,V])
        assert 0<L<H and V>0 and V not in (L,H) and (a,b) not in seen
        seen.add((a,b))
        atoms=[]
        for t,u,c in [(L,H,a-1),(H,L,1)]:
            P,rem=divmod(b*u+b*V-m*t,2)
            assert not rem
            for d,s in [(b,P),(b*m,b*u-P),(b*m,b*V-P)]:atoms.append((c*d,c*s))
        for l in range(1,7):
            for group in combinations(atoms,l):
                d,s=map(sum,zip(*group))
                assert d*(d+1)<=2*s<=d*(2*q+1-d)
    assert seen=={(a,b) for a,b,m in grid(98,15) if m==4*b-1}
    print('All subsets for',len(seen),'aggregate boundary records')
if __name__=='__main__':
    ranks_check()
    even_tables()
    odd_tables(direct())
    bound()
