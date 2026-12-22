"""Unreviewed independent referee checks. Run python3 -B referee_check.py.
No source files, libraries, precomputed data or optimization flags needed.
Each retained size gets TWO labelled rectangles, not a linear combination.
We rank the differences on successive, explicitly specified test directions.
"""
from collections import defaultdict, namedtuple
from itertools import product, combinations
from functools import lru_cache
from hashlib import sha256
from time import perf_counter
from winners import compute, block_score, members, successor

P = 65537
G = range(5)
O = range(1,5)
Eq = namedtuple('Eq','a b A B flip')
# A selected rows and B OMITTED columns in the canonical orientation.
def ones(i):
    return (1<<i)-1

def make_rect(r,c):
    return tuple(r.get(u,0) for u in G),tuple(c.get(u,0) for u in G)

def swap(i,j,n,k):
    assert 0<=i<n and 0<=j<n and i!=j and 0<k<n
    same = sum(1<<s for s in [s for s in range(n) if s not in (i,j)][:k-1])
    return same | (1<<i),same | (1<<j)

def diff(x,y):
    return {k:x.get(k,0)-y.get(k,0) for k in x.keys()|y.keys() if x.get(k,0)!=y.get(k,0)}

class Rank:
    def __init__(self):
        self.base = {}
    def __len__(self):
        return len(self.base)
    def add(self,v):
        v = {k:a%P for k,a in v.items() if a%P}
        while v:
            j = min(v)
            if j not in self.base:
                inv = pow(v[j],-1,P)
                self.base[j] = {k:(a*inv)%P for k,a in v.items()}
                return True
            x = v[j]
            for k,b in self.base[j].items():
                a = (v.get(k,0)-x*b)%P
                if a:
                    v[k] = a
                else:
                    v.pop(k,None)
        return False

def partition(L,H,best):
    # Infer saturation and the orientation from computed maxima and capacities.
    batches = defaultdict(list)
    for a,b in product(range(1,5*L),range(1,5*H)):
        if best[a][b]==min(a*H,b*L):
            flip = a*H>b*L
            A,B = (5*L-a,b) if flip else (a,5*H-b)
            q = Eq(a,b,A,B,flip)
            x,y = A%L,B%H
            s = (A+L-1)//L + (B+H-1)//H
            if s>5:
                assert (x,y,s)==(1,1,6)
                tag='corner'
            elif not x and not y:
                tag='cut' if a*H==b*L else 'reserve_whole'
            elif not y:
                tag='reserve_row' if A<=4 and B==H else 'row'
            elif not x:
                tag='reserve_col' if B<=4 and A==L else 'col'
            else:
                tag='two'
        else:
            k,x=divmod(a,L)
            l,y=divmod(b,H)
            assert k==l and x and y
            d,e=min(x,L-x),min(y,H-y)
            q=Eq(a,b,x,y,False)
            if d>=5 and e>=5:
                tag='cancel'
            elif d==e:
                tag='equal'+str(d)
            elif d<e:
                tag='smallrow'+str(d)
            else:
                tag='smallcol'+str(e)
        batches[tag].append(q)
    print('Size partition', {k:len(v) for k,v in sorted(batches.items())})
    return batches

@lru_cache(None)
def score(r,c,g):
    return block_score(r,c,g)

def check(L,H):
    start=perf_counter()
    assert __debug__ and 48<=min(L,H) and max(L,H)<P
    print('Checking',5*L,5*H,flush=True)
    best=compute(L,H)
    batches=partition(L,H,best)
    R,C = ones(L),ones(H)
    used={(q.a,q.b) for q in batches['cancel']}
    digest=sha256()
    ranks={}
    def record(q,p,t,excluded=True):
        # Check both actual labelled winners after restoring omitted columns
        # and undoing the canonical orientation. Hash witnesses in order.
        assert p!=t and (q.a,q.b) not in used
        used.add((q.a,q.b))
        for r,c in (p,t):
            if excluded:
                if q.flip:
                    r=tuple(m^R for m in r)
                else:
                    c=tuple(m^C for m in c)
            assert all(0<=m<=R for m in r) and all(0<=m<=C for m in c)
            assert (sum(map(int.bit_count,r)),sum(map(int.bit_count,c)))==(q.a,q.b)
            assert sum(score(r[g],c[g],bool(g)) for g in G)==best[q.a][q.b]
            digest.update(repr((q.a,q.b,r,c)).encode())
    def disjoint(r,c):
        assert all(not (x and y) for x,y in zip(r,c))
        return r,c
    # Whole-group cut differences on s_uv=t_u+t_v with sum(t)=0.
    cuts=Rank()
    for q in batches['cut']:
        local=Rank()
        chosen=False
        for S in combinations(G,q.A//L):
            p=disjoint(*make_rect({i:R for i in S},{j:C for j in G if j not in S}))
            coeff=[0]*5
            for u,v in product(G,repeat=2):
                if p[0][u] and p[1][v]:
                    coeff[u]+=1
                    coeff[v]+=1
            z={i:coeff[i]-coeff[4] for i in range(4)}
            if S==tuple(range(q.A//L)):
                base,t=z,p
            w=diff(z,base)
            local.add(w)
            if not chosen and cuts.add(w):
                record(q,p,t)
                chosen=True
        assert len(local)==4 and chosen
    ranks['cut']=len(cuts)
    # Swaps vs last label. A protected pair is a single class. On each
    # block the differences of profile values with the last label are
    # coordinates, since the weighted sum of all class values is zero.
    for tr in (False,True):
        tag='col' if tr else 'row'
        D,E=(H,L) if tr else (L,H)
        def params(q):
            a,b=(q.B,q.A) if tr else (q.A,q.B)
            assert not b%E
            return b//E,a//D,a%D
        keys=[(u,i) for u in G for i in range(D-1) if u or i not in (1,3)]
        slots={key:Rank() for key in keys}
        for q in sorted(batches[tag],key=params,reverse=True):
            h,k,x=params(q)
            for u,i in keys:
                basis=slots[u,i]
                if len(basis)==4:
                    continue
                for S in combinations([v for v in G if v!=u],h):
                    rest=[v for v in G if v!=u and v not in S][:k]
                    r,s=swap(i,D-1,D,x)
                    def one(mask):
                        a,b=make_rect({u:mask,**{v:ones(D) for v in rest}},{v:ones(E) for v in S})
                        return disjoint(b,a) if tr else disjoint(a,b)
                    p,t=one(r),one(s)
                    a,b=p[::-1] if tr else p
                    aa,bb=t[::-1] if tr else t
                    assert b==bb and all(m in (0,ones(E)) for m in b)
                    assert [(v,a[v]&~aa[v],aa[v]&~a[v]) for v in G if a[v]!=aa[v]]==[(u,1<<i,1<<(D-1))]
                    if basis.add({v:1 for v in G if b[v]}):
                        record(q,p,t)
                        break
                else:
                    continue
                break
            else:
                raise AssertionError(q)
        assert all(len(b)==4 for b in slots.values())
        ranks[tag]=sum(map(len,slots.values()))
    # Two partial groups. Use actual row swaps against a COLUMN PREFIX.
    # On block (u,v) test with (e_i-e_last) tensor (e_j-e_{j+1}).
    # Each prefix hits exactly one adjacent difference, so rank splits
    # into small matrices indexed by (u,v,j).
    indexed=defaultdict(list)
    for q in batches['two']:
        indexed[q.A%L,q.B%H].append(q)
    partial=defaultdict(list)
    for (x,y),eqs in sorted(indexed.items()):
        for (u,v),q in zip(((u,v) for u in G for v in G if u!=v),eqs,strict=True):
            a,b=q.A//L,q.B//H
            rest=[g for g in G if g!=u and g!=v]
            assert a+b<=len(rest)
            def pair(mask):
                return disjoint(*make_rect({u:mask,**{g:R for g in rest[:a]}},
                                           {v:ones(y),**{g:C for g in rest[a:a+b]}}))
            p,t=map(pair,swap(x-1,L-1,L,x))
            record(q,p,t)
            assert p[1]==t[1] and [g for g in G if p[0][g]!=t[0][g]]==[u]
            assert [g for g in G if t[1][g] not in (0,C)]==[v]
            z=t[1][v]
            changes=(z^(z>>1)) & ones(H-1)
            assert changes.bit_count()==1 and z==ones(y)
            r,s=p[0][u],t[0][u]
            ref=(r>>(L-1))-(s>>(L-1))
            partial[u,v,changes].append(tuple(((r>>i)&1)-((s>>i)&1)-ref for i in range(L-1)))
    def matrix_rank(rows):
        m=Rank()
        for row in rows:
            m.add(dict(enumerate(row)))
        return len(m)
    # Memoize only after forming every row of every restricted matrix.
    kinds={tuple(rows) for rows in partial.values()}
    k_rank={rows:matrix_rank(rows) for rows in kinds}
    assert len(partial)==20*(H-1) and all(z==L-1 for z in k_rank.values())
    ranks['two']=sum(k_rank[tuple(rows)] for rows in partial.values())
    print('Two-partial matrices',len(partial),'distinct',len(kinds),'ranks',sorted(set(k_rank.values())))
    del partial
    # An isolated zero in an ordinary block. No reference row or column
    # occurs in that block of the excluded rectangle.
    def single(q,index):
        u,i=divmod(index,12)
        u+=1
        s=[g for g in G if g!=u]
        r,c={u:1<<i},{u:1<<successor(i)}
        def fill(v,t,seq,size):
            for g in seq:
                if not t:
                    break
                v[g]=ones(min(t,size))
                t-=min(t,size)
            assert t==0
        fill(r,q.A-1,s,L)
        fill(c,q.B-1,s[::-1],H)
        p=make_rect(r,c)
        assert [g for g in G if p[0][g] and p[1][g]]==[u]
        return p,{(u,i,successor(i)):1}
    zeros=Rank()
    for tag in ['reserve_whole','reserve_row','reserve_col','corner']:
        for q in batches[tag]:
            p,pr=single(q,len(zeros))
            t,pt=single(q,47)
            assert zeros.add(diff(pr,pt))
            record(q,p,t)
    ranks['zeros']=len(zeros)
    # Local partial rectangles in an ordinary block. Translate the smaller
    # subsets to actual labels and include full groups before scoring.
    def ordinary(q,g,r,c):
        S=[v for v in G if v!=g][:q.a//L]
        if 2*q.A>L:
            r^=R
        if 2*q.B>H:
            c^=C
        return make_rect({g:r,**{v:R for v in S}},{g:c,**{v:C for v in S}})
    def sign(q):
        return -1 if (2*q.A>L) != (2*q.B>H) else 1
    def picks(d):
        for labels in combinations(range(12),d):
            if len({i//3 for i in labels})==d:
                yield labels
    def mask(indices):
        return sum(1<<i for i in indices)
    def both(labels,sgn,tr=False):
        step=2 if tr else 1
        return mask(labels),mask(labels if sgn>0 else
                                 (3*(i//3)+(i+step)%3 for i in labels))
    def factor(r,size):
        # Indicator minus reference value.
        return (ones(size)^r,-1) if r>>(size-1) else (r,1)
    def active(pair,g):
        r,f=factor(pair[0][g],L)
        c,h=factor(pair[1][g],H)
        assert r<4096 and c<4096
        return {(g,i,j):f*h for i in members(r) for j in members(c) if j!=successor(i)}
    aa=Rank()
    generator_ranks={}
    for d in range(1,5):
        cases=batches['equal'+str(d)]
        for s in sorted({sign(q) for q in cases}):
            q=next(q for q in cases if sign(q)==s)
            local=Rank()
            for n,I in enumerate(picks(d)):
                p=ordinary(q,1,*both(I,s))
                if not n:
                    first=active(p,1)
                local.add(diff(active(p,1),first))
            generator_ranks[d,s]=len(local)
            assert len(local)>=(11 if d==1 else 24)
        for q in cases:
            for g in O:
                for n,I in enumerate(picks(d)):
                    p=ordinary(q,g,*both(I,sign(q)))
                    if n==0:
                        t=p
                    if aa.add(diff(active(p,g),active(t,g))):
                        record(q,p,t,False)
                        break
                else:
                    continue
                break
            else:
                raise AssertionError(q)
        ranks['equal'+str(d)]=len(aa)-sum(v for k,v in ranks.items() if k.startswith('equal'))
    print('Within-block equal generators by (d,sign)',generator_ranks)
    for tr in (False,True):
        tag='smallcol' if tr else 'smallrow'
        D,E=(H,L) if tr else (L,H)
        # On each active row take a zero-sum profile supported on neutral
        # columns, compensate it at the reference row. Coordinates are
        # profile differences vs the last column. A swap with that column
        # reads one coordinate. The other orientation is transposed.
        slots={(g,j):Rank() for g in O for j in range(12,E-1)}
        for d in (4,3,2,1):
            span=Rank()
            pool=[]
            for I in picks(d):
                if span.add({i:1 for i in I}):
                    pool.append(I)
            assert len(span)==(9 if d==4 else 12)
            before=sum(map(len,slots.values()))
            for q in batches[tag+str(d)]:
                y=q.A if tr else q.B
                e=min(y,E-y)
                assert 1<=e-d<E-12
                for (g,j),basis in slots.items():
                    if len(basis)==12:
                        continue
                    a,b=swap(j-12,E-13,E-12,e-d)
                    for I in pool:
                        u,v=both(I,sign(q),tr)
                        def mixed(neutrals):
                            parts=u,v | (neutrals<<12)
                            return ordinary(q,g,*(parts[::-1] if tr else parts))
                        p,t=mixed(a),mixed(b)
                        r,c=p[::-1] if tr else p
                        rr,cc=t[::-1] if tr else t
                        row,f=factor(r[g],D)
                        assert row<4096 and r==rr
                        assert [(i,c[i]^cc[i]) for i in G if c[i]!=cc[i]]==[(g,(1<<j)|(1<<(E-1)))]
                        h=((c[g]>>j)&1)-((cc[g]>>j)&1)
                        assert h==-((c[g]>>(E-1))-(cc[g]>>(E-1)))
                        if basis.add({i:h*f for i in members(row)}):
                            record(q,p,t,False)
                            break
                    else:
                        continue
                    break
                else:
                    raise AssertionError(q)
            ranks[tag+str(d)]=sum(map(len,slots.values()))-before
        assert sum(map(len,slots.values()))==40*E-240
    assert len(used)==(5*L-1)*(5*H-1)
    assert sum(ranks.values())+len(batches['cancel'])==len(used)
    assert len(zeros)==38 and len(aa)==70
    print('Selected ranks',ranks)
    print('Total',len(used),'selected rank',sum(ranks.values()),'SHA256 of ordered witnesses',digest.hexdigest())
    print('PASS',round(perf_counter()-start,2),'s',flush=True)
    score.cache_clear()

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    for sizes in [(50,50),(48,53),(48,48),(51,48)]:
        check(*sizes)
