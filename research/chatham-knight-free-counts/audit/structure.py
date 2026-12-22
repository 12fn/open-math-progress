"""Independent local checks of the reductions and the summations."""
from review import *
rng=Random(7243)
def area_tests():
    for s in range(1,9):
        # Two horizontal lines, independently allow a rook or white on each
        # occupied square where legal. Test forced labels as well as bound.
        for x,y in product(range(1<<s),repeat=2):
            def can(v,w):
                return not v&(w<<1|w>>1) or v.bit_count()==1 and not v&w
            # White on the top can always face out. On bottom each diagonal
            # contact would require a rook, hence the whole line a singleton.
            if not can(y,x):continue
            num=x.bit_count()+y.bit_count()
            bound=2*((s+1)//2)
            assert num<=bound
            if s%2 and num==bound:
                assert x==y==sum(1<<i for i in range(0,s,2))
                assert x&y==x
            if any(v.bit_count()==1 and not v&w for v,w in [(x,y),(y,x)]):
                assert num<=s
    for m,n in [(1,1),(1,2),(2,1),(3,3),(5,5),(10**90+1,10**90-1)]+[
        (rng.randrange(1,10**18),rng.randrange(1,10**18)) for _ in range(2000)]:
        assert F(m,n)==max(n*((m+1)//2),m*((n+1)//2))
        if m%2==0:assert F(m,n)==m*((n+1)//2)
        if n%2==0:assert F(m,n)==n*((m+1)//2)
        if m%2==n%2==1:
            m,n=max(m,n),min(m,n)
            if m>n:assert F(m,n)-F(m-2,n)==n+1
            if n>1:assert F(n,n)-F(n-2,n-2)==2*n-1
        a,r=divmod(m,3); k=2*a+r
        assert k==(2*m+2)//3 and 2*k>m
        if m>=4:
            d=2*k-m-2
            assert d==m-2*a-2>=0 and m-2-3*d==4-2*r
            assert 3*d==m-(6-2*r)
            assert 2*m+2==3*k+2-r>1+2*(m-1)
            b=1+n//2
            assert 2*m+2+(b-1)*2*k==k*(2*b+1)+2-r
    for s in range(3,1001,2):
        v={(i,j) for i in range(1,s+1,2) for j in (s-1,s)}
        h={(i,j) for j in range(1,s-1,2) for i in (1,2)}
        assert len(h|v)==2*s and (3,s-1) in v and (2,s-2) in h
    print('strip, induction, capacity algebra passed')

def check_odd():
    # Direct generation of x,y in (2) from the top, with no D assumption.
    def words(m):
        def rec(x,y,total):
            if total+3*(m-len(x))<2*m+2:return
            if len(x)==m:
                assert total==2*m+2
                yield (frozenset(i+1 for i,v in enumerate(x) if not v),
                       frozenset(i+1 for i,v in enumerate(y) if v))
                return
            for i,j in product(range(2),repeat=2):
                if len(x)>1 and (i*y[-1]*x[-2] or j*x[-1]*y[-2]):continue
                yield from rec(x+[i],y+[j],total+2*i+j)
        yield from rec([],[],0)
    for m in range(4,21):
        lists=Counter()
        patterns=set()
        for bits in range(1<<(m-4)):
            D=frozenset(i+3 for i in range(m-4) if bits>>i&1)
            if D&{4,m-3} or any(i+2 in D or i+4 in D for i in D):continue
            Y=frozenset({1,m}|{i+j for i in D for j in [-1,1]})
            x=set(range(1,m+1))-D
            assert all(len({i-1,i+1}&x)==1 for i in Y)
            assert all(len({i-1,i+1}&Y)<=1 for i in x)
            free={i for i in x if not {i-1,i+1}&Y}
            assert all(({i-2,i+2}&x) and (i in Y or {i-1,i+1}&x) for i in free)
            assert len(free)==m-2-3*len(D) and len(Y)==2+2*len(D)
            assert len(x)+len(Y)==m+2+len(D)
            patterns.add((D,Y));lists[len(D)]+=1
        if m<=13:assert patterns==set(words(m))
        assert all(lists[d]==M(m,d) for d in range(m+1))
        q,r=divmod(m,3)
        d=q+r-2
        assert any(D==frozenset(range(3,3*d+1,3)) for D,Y in patterns)
        for b in [1,2,3,9,53]:
            assert sum(2**((b+1)*(m-2-3*len(D))) for D,Y in patterns
                       if b==1 or len(D)==d)==formula(m,2*b+1)[1]
    # Independent weighted path recursion on parity lists
    for m in [4,5,6,7,8,1000,1001,1002]+[rng.randint(4,250) for _ in range(35)]:
        pol=[1]
        for p in [0,1]:
            coeff=[[1],[1],[1]]
            for i in range(3,m-1):
                if i%2==p and i not in {4,m-3}:
                    v=coeff[-1]+[0]*(len(coeff[-3])+1-len(coeff[-1]))
                    for j,c in enumerate(coeff[-3]):v[j+1]+=c
                    coeff.append(v)
            z=[0]*(len(pol)+len(coeff[-1])-1)
            for i,x in enumerate(pol):
                for j,y in enumerate(coeff[-1]):z[i+j]+=x*y
            pol=z
        a,r=divmod(m,3); d=a+r-2
        assert len(pol)==d+1
        assert pol[d]==M(m,d)
        assert sum(c*4**(m-2-3*i) for i,c in enumerate(pol))==formula(m,3)[1]
        for b in (2,71,5000):assert pol[d]*4**((b+1)*(2-r))==formula(m,2*b+1)[1]
    print('three columns, D and extensions passed')

def words(a,r):
    # All strip occupancies satisfying triple saturation, no boundary rule.
    for part in product(['110','101','011'],repeat=a):
        w=''.join(part)+'1'*r
        if '111' in w:continue
        t=part.count('110');u=a-part.count('011')
        assert w=='110'*t+'101'*(u-t)+'011'*(a-u)+'1'*r
        assert r==0 or u==a and (r==1 or t==a)
        yield t,u,{(i,i%2) for i,x in enumerate(w) if x=='1'}

def geometry(cells):
    isolated=set()
    for i,j in cells:
        up=(i-1,j-1) in cells or (i-1,j+1) in cells
        down=(i+1,j-1) in cells or (i+1,j+1) in cells
        if up and down:return None
        if not up and not down:isolated.add((i,j))
    return isolated

def seam(a,r,deep):
    opts=list(words(a,r))
    assert len(opts)==[comb(a+2,2),a+1,1][r]
    graph={}
    for t,u,c in opts:
        assert len(geometry(c))==[2*(t<u),1,0][r]
        graph[t,u]=[]
        for g,h,v in opts:
            d={(i,j+2) for i,j in v}
            actual=geometry(c|d)
            rule=(t==g or t%2==0 and abs(t-g)==1) and (u==h or u%2==1 and abs(u-h)==1)
            assert rule==(actual!=None),(a,r,t,u,g,h)
            if rule:
                assert actual==geometry(c)|geometry(d)
                graph[t,u].append((g,h))
    if not deep:return
    cells={(t,u):v for t,u,v in opts}
    def extend(path,b):
        if len(path)==b:
            yield path
            return
        for q in graph[path[-1]] if path else graph:
            yield from extend(path+[q],b)
    for b in [1,2,3,4,7]:
        P=E=0
        corners=Counter()
        for path in extend([],b):
            s={(i,j+2*z) for z,q in enumerate(path) for i,j in cells[q]}
            free=geometry(s)
            sums=Counter(i+j for i,j in s);diff=Counter(i-j for i,j in s)
            bi={(i,j) for i,j in free if sums[i+j]==diff[i-j]==1}
            if b>=2 and bi:
                assert not r and (a==1 or b==2) and len(bi)==1
                assert len(free)==2
                corners.update(bi)
            p=2**len(free)
            P+=p; E+=3**len(bi)*2**(len(free)-len(bi))-p
        if corners:
            assert corners==Counter({(i,j):1 for i in (0,3*a-1) for j in (0,2*b-1) if (i+j)%2==0})
        assert (P,E)==even(a,r,b),(a,b,r,P,E)

def path_counts(a,b):
    # Enumerate moves based only on orientation, no t <= u after start.
    def paths(x,par):
        yield (x,)*b
        if x%2==par:
            for y in (x-1,x+1):
                if 0<=y<=a:
                    for k in range(1,b):yield (x,)*k+(y,)*(b-k)
    sizes=Counter()
    for t in range(a+1):
        for u in range(t,a+1):
            for x,y in product(paths(t,0),paths(u,1)):
                g=tuple(j-i for i,j in zip(x,y))
                if t<u:
                    sizes['unconstrained']+=1
                    if min(g)<=0:
                        assert u==t+1 and not t%2
                        if x[-1]<t or y[-1]>u:sizes['tmp']+=1
                        elif x[-1]==t or y[-1]==u:sizes['one']+=1
                        else:sizes['exchange']+=1
                if min(g)<0:continue
                j=b-g.count(0)
                typ='strict' if j==b else 'same' if not j else 'first' if not g[0] else 'last' if not g[-1] else 'internal'
                sizes[typ,j]+=1
    z=b-1; q=(a+1)//2
    assert sizes['unconstrained']==comb(a+1,2)+(a*a+a%2)*z+(comb(a,2)+q)*z*z
    assert (sizes['one'],sizes['exchange'],sizes['tmp'])==(2*q*z,q*z*z,(a-1)*comb(z,2))
    assert sizes['same',0]==a+1 and sizes['strict',b]==strict(a,b)
    for j in range(1,b):
        assert (sizes['first',j],sizes['last',j],sizes['internal',j])==(2*(a//2),2*q,(a-1)*(j-1))

def identities():
    for a in range(1,11):
        for b in range(1,10):path_counts(a,b)
    for a,b in [(1,1),(1,2),(1,50000),(2,3),(10**100,2),(10**100+1,50000)]+[
            (rng.randrange(1,10**18),rng.randrange(1,500)) for _ in range(300)]:
        z=b-1;q=(a+1)//2
        total=comb(a+1,2)+(a*a+a%2)*z+(comb(a,2)+q)*z*z
        assert strict(a,b)==total-q*z*(2+z)-(a-1)*comb(z,2)>=1
        P=even(a,0,b)[0]
        assert 18*P==4**b*(30*a+(a-1)*(9*(a-1)*b*b+33*b-32))+2*a-14
        if b<1000:
            assert 3*sum(4**j for j in range(1,b))==4**b-4
            assert 9*sum((j-1)*4**j for j in range(1,b))==(3*b-7)*4**b+16
        if b>1:
            assert formula(7,2*b)==(10*b,(2*b+1)**2*4**b,0)
            assert formula(7,2*b+1)==(10*b+6,2*4**(b+1),0)
        assert formula(3,2*b+1)==(4*b+3,2*4**(b+1),0)
        assert formula(4,2*b+1)==(6*b+4,4**(b+1),0)
        assert formula(6,2*b+1)==(8*b+6,16**(b+1),0)
    assert [formula(7,n) for n in (1,2,3)]==[(7,2187,2059),(10,81,45),(16,1056,0)]
    print('boundary classes, sums, special cases passed')

if __name__=='__main__':
    area_tests()
    check_odd()
    for a in range(1,9):
        for r in range(3):seam(a,r,a<=5)
    print('strip words, seams, free sites and bishop exceptions passed')
    identities()
