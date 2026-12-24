"""Finite checks of the single steps of the proofs. They test the steps and prove nothing about large n."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb

def raw(word, pairs):  # Lemma 2: compare the two words directly
    left = {x:i for i,(x,y) in enumerate(pairs)}
    right = {y:i for i,(x,y) in enumerate(pairs)}
    assert len(left)==len(right)==len(pairs) and left.keys().isdisjoint(right)
    assert [left[x] for x in word if x in left]==[right[x] for x in word if x in right]

def norm(w, subset):
    ren = {}
    return tuple(ren.setdefault(x,len(ren)) for x in w if x in subset)

def exact(w):
    alphabet = set(w)
    for s in range(len(alphabet)//2,0,-1):
        seen = {}
        for A in combinations(alphabet,s):
            A = frozenset(A)
            v = seen.setdefault(norm(w,A),[])
            if any(B.isdisjoint(A) for B in v): return s
            v.append(A)
    return 0

def ranks(orders, family):
    # Lemma 4 and Lemma 9: longest chains in intersections of the orders, storing explicit witnesses.
    vec = {x:[] for x in orders[0]}
    best = ()
    for I in family:
        pos = [{v:k for k,v in enumerate(orders[i])} for i in I[1:]]
        dp = {}
        for x in orders[I[0]]:
            prev = max((v for y,v in dp.items() if all(p[y]<p[x] for p in pos)),
                       default=(),key=len)
            dp[x] = prev+(x,)
            vec[x].append(len(dp[x]))
            if len(dp[x])>len(best): best=dp[x]
    assert len(set(map(tuple,vec.values())))==len(vec)
    assert len(best)**len(family)>=len(vec)
    return best

def orders_check():
    for k,s in [(3,5),(5,3)]:
        fam = list(combinations(range(k),(k+1)//2))
        count=0
        for tail in product(permutations(range(s)),repeat=k-1):
            orders = (tuple(range(s)),)+tail
            best=ranks(orders,fam)
            # Independent check by restricting the original lists.
            assert any(all(tuple(x for x in orders[i] if x in best)==best for i in I) for I in fam)
            count+=1
        print(k,"orders on",s,"objects, normalized cases",count)
    lines = {tuple(sorted([x,y,x^y])) for x,y in combinations(range(1,8),2)}
    ah = [row+(8+2*i,9+2*i) for row in lines for i in range(5)]
    ah += [tuple(8+2*i+j for i,j in enumerate(bits))
           for bits in product(range(2),repeat=5) if sum(bits)%2==0]
    masks = {sum(1<<(i-1) for i in row) for row in ah}
    assert len(masks)==51 and all(len(set(row))==5 for row in ah)
    for red in range(1<<17):
        assert any((red&m) in (0,m) for m in masks)
    print("the 51 sets, colourings of 17 points",1<<17)
    for h in range(1,5):
        orders=[sorted(product(range(h),repeat=3),key=lambda t:tuple(x*y for x,y in zip(t,a)))
                for a in [(1,1,-1),(1,-1,1),(-1,1,1)]]
        assert len(ranks(orders,[(0,1),(0,2),(1,2)]))==h
    print("three lexicographic orders, longest common order h for h^3 objects, h=1..4")

def cap_check():
    # The counting step (14) of Lemma 11, for all choices of batches, independent of orders.
    # D=4, threshold=2, output cap=4, allowed minimum ceil(d/4)
    # equals floor(d^(1/q)) for 1<=d<=4, q>=3.
    for b,size in [(2,3),(3,2)]:
        universe = list(product(range(size),repeat=b))
        total = 0
        def visit(i,deg,s,n):
            nonlocal total
            if i==size:
                assert n<=4*b*s
                assert all(v<=4 for v in deg.values())
                total+=1
                return
            avail=[t for t in inp if t[0]==i and all(deg[j,t[j]]<2 for j in range(1,b))]
            for k in range(min(len(avail),1),min(len(avail),2)+1):
                for batch in combinations(avail,k):
                    tmp=deg.copy()
                    tmp.update((j,t[j]) for t in batch for j in range(1,b))
                    visit(i+1,tmp,s+k,n)
        for mask in range(1<<len(universe)):
            inp=[x for i,x in enumerate(universe) if mask>>i&1]
            visit(0,Counter(),0,len(inp))
        print("degree caps, grid",size,"^",b,"all supports and allowed batches",total)
    # The same with threshold 1 and batches of one signature.
    losses=0
    for inp in product(range(8), repeat=3):
        used=set()
        for row in inp:
            losses+=(row & sum(1<<i for i in used)).bit_count()
            avail=[i for i in range(3) if row>>i&1 and i not in used]
            if avail: used.add(avail[0])
        assert sum(x.bit_count() for x in inp)<=6*len(used)
    print("degree caps, threshold 1, 512 supports, blocked signatures",losses)

def tree_check():
    # Inequality (9) and the reservations inside one interval. Full signatures are unique if each head has its own block.
    types=((0,2),(0,3),(1,3))
    count=lost=0
    for n in range(1,10):
        for word in product(range(3),repeat=n):
            count+=1
            freq=Counter(word)
            H=max(freq.values())  # multiplicity bound, possibly sharper than the number of head blocks
            level=[word]
            sums=Counter()
            depth=0
            while level:
                nxt=[]
                reserved=set()
                charged=0
                for w in level:
                    assert len(w)*(1<<depth)<=3*n
                    if len(w)>1: nxt.extend((w[:len(w)//2],w[len(w)//2:]))
                    cnt=Counter(w)
                    for m in (3,4,5):
                        sums[m]+=sum(s>=m for s in cnt.values())
                    elig=[x for x,s in cnt.items() if s>=3]
                    avail=[x for x in elig if reserved.isdisjoint(types[x])]
                    charged+=len(elig)-len(avail)
                    local=set()
                    kept=0
                    for t in avail:
                        if local.isdisjoint(types[t]):
                            local.update(types[t])
                            kept+=1
                    assert len(avail)<=4*kept
                    reserved.update(local)
                # Each block belongs to at most two types with frequency <=H.
                assert charged<=len(reserved)*2*H
                lost+=charged
                depth+=1
                level=nxt
            for m in (3,4,5):
                assert (sums[m]+len(freq))*(m-1)>=n
    print("tree inequality and reservations",count,"lists, charged",lost)
    for n in range(17,41):
        nodes=[n]
        rich=0
        while nodes:
            rich+=sum(x>=17 for x in nodes)
            nodes=[y for x in nodes if x>1 for y in (x//2,x-x//2)]
        assert 16*(rich+1)>=n
    print("tree inequality, threshold 17, constant lists of lengths 17..40")

def assembly():
    # Two red intervals, with a blue block between them and a later shared
    # blue block in the first node. Two pairs in that node share a tail.
    # Enumerate all local permutations, including incompatible arrangements.
    hist=Counter()
    for first in permutations("abcd"):
        for common in permutations("abcd"):
            for u,v,z,g,h in product(("ab","ba"),("cd","dc"),("ef","fe"),("ef","fe"),("ef","fe")):
                w=''.join(first)+u+v+z+''.join(common)+g+h
                ok=all((order.index('a')<order.index('c'))==(order.index('b')<order.index('d'))
                       for order in (first,common))
                pairs=[('a','b'),('c','d'),('e','f')]
                match=norm(w,set('ace'))==norm(w,set('bdf'))
                if ok:
                    assert match
                    raw(w,pairs)
                # Best certified subcollection in this fixed pairing.
                lower=3 if ok else 2
                raw(w,pairs if ok else pairs[::2])
                opt=exact(w)
                assert opt>=lower
                hist[lower,opt]+=1
    print("interleaved intervals (certified, largest)",sorted(hist.items()))

def colour_check():
    cases=0
    for r in (3,4):
        for q in range(r,r+3):
            edges=list(combinations(range(q),r))
            counts=Counter()
            for col in product(range(r),repeat=q):
                for e in edges:
                    if all(col[x]==i for i,x in enumerate(e)): counts[e]+=1
                cases+=1
            assert all(counts[e]==r**(q-r) for e in edges)
        for K in range(1,8):
            for q in range(1,K+1):
                H=(K+q-1)//q
                bad=sum(len({x*q//K for x in s})<r for s in product(range(K),repeat=r))
                assert bad<=comb(r,2)*K**(r-1)*H
    print("interval colourings",cases,"and repeated-interval counts r=3,4 K<=7")

orders_check()
cap_check()
tree_check()
colour_check()
assembly()

def full_selection():
    # Test the actual 17 -> 5 -> 3 -> 2 indexing, including the two
    # global label restrictions, in a 3 by 2 grid. The proof permits
    # arbitrary choices. Break ties by smallest label and signature.
    lines=sorted({tuple(sorted((a-1,b-1,(a^b)-1))) for a,b in combinations(range(1,8),2)})
    sets=[row+(7+2*i,8+2*i) for row in lines for i in range(5)]
    sets += [tuple(7+2*i+j for i,j in enumerate(bits))
             for bits in product(range(2),repeat=5) if sum(bits)%2==0]
    types=list(product(range(3),range(2)))
    def largest(groups):
        key=max(groups,key=lambda g:len(groups[g]))
        return groups[key],key
    def chain(objs, indices, coord, fam, limit):
        # Find a common order by exhaustive subsets, sufficient for this grid.
        for k in range(min(len(objs),limit),0,-1):
            for I in fam:
                ids=tuple(indices[i] for i in I)
                for sub in combinations(objs,k):
                    orders={tuple(sorted(sub,key=lambda t:pos[t,i][coord])) for i in ids}
                    if len(orders)==1: return list(sub),ids
        raise AssertionError
    hist=Counter()
    for mask in range(1,64):
        active=[t for j,t in enumerate(types) if mask>>j&1]
        for phase in range(17):
            # Distinct vertices in each of 17 head blocks. All ranks are
            # derived from one actual word, with tail orders varied by phase.
            def key(t,i,c):
                x,y=t
                return ((19*x+13*y+phase*(i+1)*(1+x+y)+7*i*c*(x+2*y+1))%29,t)
            w=[]
            for i in range(17):
                w.extend((t,i) for t in sorted(active,key=lambda t:key(t,i,0)))
            for j in range(2):
                for a in range(3-j):
                    for i in range(17):
                        w.extend((t,i) for t in sorted(active,key=lambda t:key(t,i,j+1)) if t[j]==a)
            pos={z:[] for z in w}
            for k,z in enumerate(w): pos[z].append(k)
            for extended in (False,True):
                cur,indices=active,tuple(range(17))
                for j,fam in enumerate((sets,list(combinations(range(5),3)))):
                    groups={}
                    load=Counter()
                    for a in range(3-j):
                        avail=[t for t in cur if t[j]==a and (j or load[t[1]]<2)]
                        if not avail: continue
                        # Literal root-floor rule takes one here. Also try
                        # longer agreeing batches with the same degree cap.
                        batch,label=chain(avail,indices,j+1,fam,3 if extended else 1)
                        groups.setdefault(label,[]).extend(batch)
                        if not j:
                            load.update(t[1] for t in batch)
                            assert max(load.values())<=2
                    cur,indices=largest(groups)
                chosen,(a,b)=chain(cur,indices,0,list(combinations(range(3),2)),6)
                raw(w,[((t,a),(t,b)) for t in chosen])
                hist[extended,len(chosen)]+=1
    print("17 -> 5 -> 3 -> 2 (longer batches, certified size)",sorted(hist.items()))
full_selection()

def global_reservations():
    # All subfamilies of 3 head intervals times a 2 by 2 tail grid.
    # A selected triple represents one pair. Realize two copies using
    # separate head blocks so that all full signatures are distinct.
    grid=list(product(range(3),range(2),range(2)))
    total=lost=0
    for mask in range(1<<len(grid)):
        A=[t for j,t in enumerate(grid) if mask>>j&1]
        deg=Counter((j,t[j]) for t in A for j in (1,2))
        B=2*max(deg.values(),default=0)
        forbidden=set()
        taken=[]
        blocked=0
        for i in range(3):
            choice=[]
            for t in A:
                if t[0]!=i: continue
                if any((j,t[j]) in forbidden for j in (1,2)):
                    blocked+=2
                else: choice.append(t)
            if choice:
                t=choice[-1]
                taken.append(t)
                forbidden.update((j,t[j]) for j in (1,2))
        assert blocked<=B*len(forbidden)<=2*B*len(taken)
        w=[(t,a) for j in range(3) for t in sorted(A,key=lambda t:t[j]) for a in (0,1)]
        raw(w,[((t,0),(t,1)) for t in taken])
        total+=1
        lost+=blocked
    print("global reservations",total,"supports, blocked edges",lost)
global_reservations()
