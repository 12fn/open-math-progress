"""Independent certificates from rooted tree elimination. Run python3 -B audit_check.py."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter

# A rooted tree is a tuple of (number of copies, subtree) pairs.
def branches(*groups):
    return tuple((count, tree) for count, tree in groups if count)

def star(d):
    return branches((d, ()))

def grouped(trees):
    return tuple((k,t) for t,k in Counter(trees).items())

def balanced(a, n):
    return grouped(star((a-1+i)//n) for i in range(n))

def path_tree(a, n, e, high=False):
    # The exceptional path is root -> first -> bridge -> last.
    loads = [(a-2-e+i)//(n-1) for i in range(n-1)]
    first = branches((loads.pop(-1 if high else 0), ()), (1, branches((1, star(e)))))
    return grouped([first] + [star(d) for d in loads])

def root_bounds(tree, copies=1):
    # Eliminate children at x. A nonpositive pivot rules out x > rho.
    # For D the two twin roots are constrained equal, so each first-level
    # child gets copies times the root value. Equivalent symmetric coupling
    # sqrt(copies) to the unit uniform combination of the twin roots.
    def test(x, record=False):
        ratios = {}
        def visit(t):
            if t in ratios:
                return ratios[t]
            p = x
            for count, child in t:
                r = visit(child)
                if r is None:
                    return None
                p -= count*r
            if p <= 0:
                return None
            ratios[t] = 1/p
            return ratios[t]
        p = x
        for count, child in tree:
            r = visit(child)
            if r is None:
                assert not record
                return False
            p -= copies*count*r
        return ratios if record else p > 0
    lo, hi = F(0), F(1)
    while not test(hi):
        hi *= 2
    for _ in range(64):
        x = (lo+hi)/2
        if test(x):
            hi = x
        else:
            lo = x
    # All non-root pivots must be positive even at lo. Every child/parent
    # ratio decreases in x there, by induction from the leaves.
    def entries(x):
        r = test(x, True)
        def walk(t, value, count, level):
            yield level, count, value
            for mult, child in t:
                yield from walk(child, value*r[child]*(copies if level==0 else 1),
                                mult*(1 if level==0 else count), level+1)
        return list(walk(tree, F(1), copies, 0))
    return entries(hi), entries(lo), (lo, hi)

def sqrt_box(f):
    s = isqrt((f.numerator << 160)//f.denominator)
    return F(s,1<<80), F(s+1,1<<80)

def scores(tree, a, n, copies=1, peak=False):
    low, high, lam = root_bounds(tree, copies)
    def stats(rows):
        assert sum(k for d,k,x in rows if d%2==0)==a
        assert sum(k for d,k,x in rows if d%2)==n
        if peak:
            assert copies==1 and all(x<1 for d,k,x in rows if d)
        return (sum(k*x for d,k,x in rows),sum(k*x for d,k,x in rows if d%2==0),
                sum(k*x*x for d,k,x in rows), max(x for d,k,x in rows))
    L, U = stats(low), stats(high)
    norm = sqrt_box(L[2])[0], sqrt_box(U[2])[1]
    result = []
    for i,size in enumerate((a+n,a)):
        for l,h in (norm,(L[3],U[3]),(L[0],U[0])):
            assert 0 < l <= h
            corners = [(size-s)/den for s in (L[i],U[i]) for den in (l,h)]
            result.append((min(corners),max(corners)))
    return result + [(1/norm[1],1/norm[0]),lam]

def compare(t,h):
    if t[0] > h[1]:
        return 1
    assert t[1] < h[0], 'unresolved'
    return -1

def digits(box, places=10):
    l,h = box
    assert int(l*10**places)==int(h*10**places)
    return str(int(l*10**places)).zfill(places+1)

def family():
    losses = [[] for i in range(7)]
    two = [[] for i in range(4)]
    count = 0
    for n in range(4,64):
        for a in range(2,n-1):
            count += 1
            h = scores(balanced(a,n),a,n,peak=True)
            t = scores(path_tree(a,n,a-2),a,n,peak=True)
            for i in range(7):
                if compare(t[i],h[i]) < 0:
                    if a==2 and i>=3:
                        two[i-3].append(n)
                    else:
                        losses[i].append((a,n))
            if (a,n)==(14,18):
                print('14,18 coordinates x 10^10 truncated T H',digits(t[6]),digits(h[6]))
            if (a,n)==(3,7):
                for power in (1,2):
                    def scaled(s):
                        return tuple(s[0][i]*sqrt_box(s[7][i])[i]**power for i in (0,1))
                    assert compare(scaled(t),scaled(h))==-1
    print(count, 'pairs, losses in L2/max/sum order then coordinate')
    for row in losses:
        print(row)
    print('a=2 first-part and coordinate losses',[(min(r),max(r),len(r)) if r else None for r in two])

def extra():
    for a,n in [(5,7),(6,7),(7,7),(9,7),(10,7),(14,8),(20,8),(26,9),(60,54)]:
        h = scores(balanced(a,n),a,n)
        wins = []
        for e in range(a-1):
            for high in (False,True):
                tree = path_tree(a,n,e,high)
                t = scores(tree,a,n)
                if t[0][0]>h[0][1]:
                    wins.append((t[0][0],e,high))
        assert wins
        print(a,n,'best certified e among low-first e <= 7',
              max(w for w in wins if w[1]<=7 and not w[2])[1])

def doubles():
    for ell in range(1,90):
        a=2*ell+2
        h = scores(balanced(a,2),a,2)
        d = scores(branches((2,star(ell))),a,2,copies=2)
        assert compare(d[7],h[7])==1
        assert compare(d[0],h[0])==(1 if ell>=44 else -1)
    print('D crossover 43/44 confirmed through 89')

def numerical_rows():
    """Certify scores of the trees listed in the table in proof.md, without assuming optimality."""
    import re
    from pathlib import Path
    rows = 0
    for line in (Path(__file__).resolve().parent.parent/'proof.md').read_text(encoding='utf-8').splitlines():
        if not line.startswith('| ('):
            continue
        _,pair,val,base,nb,_=line.split('|')
        a,n=map(int,re.findall(r'\d+',pair))
        adj=[[] for _ in range(a+n)]
        j=a
        for token in nb.strip().split(', '):
            word,_,count=token.partition(' ×')
            for _ in range(int(count or 1)):
                for i in map(int,word):
                    adj[i].append(j)
                    adj[j].append(i)
                j+=1
        assert j==a+n
        seen=set()
        def build(i,p):
            assert i not in seen
            seen.add(i)
            return grouped(build(k,i) for k in adj[i] if k!=p)
        tree=build(0,-1)
        assert len(seen)==a+n
        for graph,num in [(tree,val),(balanced(a,n),base)]:
            low,high=scores(graph,a,n)[0]
            assert F(num.strip())-F(1,200000)<low<=high<F(num.strip())+F(1,200000)
        rows+=1
    assert rows==14
    print(rows,'table rows round correctly')

def constants():
    n=64
    M=F(123,2)
    assert ((1-3/(2*M))/2)**2*F(n,n+1)>F('.484')**2
    assert 9*n*n/(4*M*M)<F('2.44')
    assert F(3,n)<F('.047') and (n-1)/(2*M)<F('.513')
    assert 8/(2*M)<F('.066') and n*(n-3)/(4*M*M)<F('.259')
    c=n*n/((n-2)*M)
    assert (1+F('3.5')/8)*c<F('1.55') and c*c<F('1.2')
    assert F('1.55')/n<F('.0243') and F('1.2')/8**5<F('.0001')
    assert 9/(8*M)<F('.019') and n*(n-1)/((n-3)*M)<F('1.08')
    assert 9*n/(4*M*M)<F('.04') and 2*n/((n-3)**2*M*M)<F('.01')
    assert (n/M)**2<F('1.084') and (1+F(1,61))**2+F(1,61**2)<F('1.04')
    assert F('.9733')**2>F(1,2)+1/sqrt_box(F(5))[0]
    assert F('.0267')*(85-sqrt_box(F(85))[1])>2
    print('endpoint constants verified')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    family()
    doubles()
    extra()
    numerical_rows()
    constants()
