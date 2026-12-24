"""The construction of Section 4 of the paper, on 13 example trees. Prints one JSON object per tree.

A tree is a list of parents, with root 0. Unlike the paper, the program also looks for groups on six legs
when fewer than 32 positions are left in a block. This may add groups and never removes one."""
from collections import defaultdict
from functools import lru_cache
from random import Random
import json


def six(xs):
    # First three with unequal gaps, then avoid at most 7 and 18 later values.
    p, q = xs[:2]
    for r in xs[2:]:
        if r != 2*q-p:
            break
    else:
        return
    a, b = q-p, r-q
    forbidden = {2*a, 2*b, 2*(a+b)}
    bad = forbidden | {x//2 for x in (a, b, a+b, abs(a-b)) if x%2 == 0}
    rest = [x for x in xs if x > r]
    if not rest:
        return
    s = rest[0]
    for t in rest[1:]:
        if t-s in bad:
            continue
        d = t-s
        for u in rest:
            e = u-t
            if e > 0 and d != e and e not in bad and d+e not in bad and abs(d-e) not in forbidden:
                return p,q,r,s,t,u


@lru_cache(maxsize=4096)
def template(a,b,d,e,L):
    offsets = []
    for f,g,h,k,flip in ((a,b,d,e,0),(d,e,a,b,1)):
        for y in (g,-f-g,f):
            sides = [[i*h+j*k+(-1)**(i+j+flip+s)*y for i in range(2) for j in range(2)]
                     for s in range(2)]
            offsets.append(sides)
    bad = set()
    for A,B in offsets:
        assert len(set(A+B)) == 8
        bad.update(x-y for x in A+B for y in A+B)
    blocked, centers = set(), []
    for c in range(L//4+1,3*L//4+1):
        if c not in blocked:
            centers.append(c)
            blocked.update(c+t for t in bad if t > 0)
    return offsets,centers


def solve(parent):
    n = len(parent)
    kids = [[] for _ in parent]
    for j in range(1,n):
        assert 0 <= parent[j] < j
        kids[parent[j]].append(j)
    H, deep, b, pref = [1]*n, [-1]*n, [0]*n, [-1]*n
    records = [None]*n
    # Prefix and group instructions refer to starts of downward paths.
    for v in reversed(range(n)):
        ch = kids[v]
        if not ch:
            records[v] = []
            continue
        ranked = sorted(ch,key=lambda w:-H[w])
        deep[v] = ranked[0]
        H[v] += H[deep[v]]
        pref[v] = max(ch,key=lambda w:b[w])
        best, rec = sum(b[w] for w in ch), [('child',w) for w in ch if b[w]]
        def pairs(us):
            return [('pair',x,y,H[y]) for x,y in zip(us[::2],us[1::2])]
        siblings = pairs(ranked)
        score = sum(z[-1] for z in siblings)
        if score > best:
            best,rec = score,siblings
        bins, multi = defaultdict(list), []
        w,x = v,0
        while w >= 0:
            if len(kids[w]) > 1:
                exits = sorted((j for j in kids[w] if j != pref[w]),key=lambda j:-H[j])
                multi.extend(pairs(exits))
                j = exits[0]
                L = 1 << (H[j].bit_length()-1)
                if L >= 32:
                    bins[L,x//(L//4+1)].append((x,j))
            w,x = pref[w],x+1
        score = sum(z[-1] for z in multi)
        if score > best:
            best,rec = score,multi
        scales = defaultdict(list)
        for (L,_),entries in bins.items():
            by_x = dict(entries)
            xs = list(by_x)
            while len(xs) >= 6:
                pos = six(xs[:32])
                if not pos:
                    assert len(xs)<32
                    xs.pop(0)
                    continue
                p,q,r,s,t,u = pos
                data = template(q-p,r-q,t-s,u-t,L)
                scales[L].append(('six',[by_x[i] for i in pos],data,24*len(data[1])))
                xs = xs[xs.index(u)+1:]
        for groups in scales.values():
            score = sum(g[-1] for g in groups)
            if score > best:
                best,rec = score,groups
        b[v],records[v] = best,rec

    def path(j,k):
        out = []
        for _ in range(k):
            assert j >= 0
            out.append(j)
            j = deep[j]
        return out
    out = [[],[]]
    worklist = [0]
    count = defaultdict(int)
    while worklist:
        for op in records[worklist.pop()]:
            count[op[0]] += 1
            if op[0] == 'child':
                worklist.append(op[1])
            elif op[0] == 'pair':
                for s in range(2):
                    out[s].extend(path(op[1+s],op[3]))
            else:
                _,legs,(offsets,centers),_ = op
                for j,pattern in zip(legs,offsets):
                    leg = path(j,H[j])
                    for s in range(2):
                        for c in centers:
                            for t in pattern[s]:
                                assert 1 <= c+t <= H[j]
                                out[s].append(leg[c+t-1])
    assert len(out[0]) == len(out[1]) == b[0]
    k = H[0]//2
    P = path(0,2*k)
    return out, [P[:k],P[k:]], dict(count)


def extend(p,v,length):
    for _ in range(length):
        p.append(v)
        v = len(p)-1
    return v


def comb(lengths):
    p = [-1]+list(range(len(lengths)-1))
    for i,h in enumerate(lengths):
        extend(p,i,h)
    return p


def examples():
    rng = Random(1386)
    yield 'recursive', [-1]+[rng.randrange(i) for i in range(1,3000)]
    yield 'caterpillar', list(range(-1,899))+[rng.randrange(900) for _ in range(2100)]
    p = [-1]
    for i in range(1,78):
        extend(p,0,i)
    yield 'spider',p
    yield 'binary',[-1]+[(i-1)//2 for i in range(1,4095)]
    yield 'full_block',comb([128]*33)
    yield 'uniform',comb([64]*50)
    yield 'random_teeth',comb([rng.randrange(64,123) for _ in range(36)])
    yield 'ruler',comb([i&-i for i in range(1,513)])
    yield 'isolated',comb([16 if i%40==0 else 0 for i in range(2200)])
    yield 'mixed',comb([128 if i in (1,2,5,8,11,15,19,20,23,24,27,31) else 32 for i in range(64)])
    p = [-1]
    for _ in range(3):
        base = len(p)
        extend(p,0,35)
        for i in range(35):
            extend(p,base+i,64 if i%17 in (0,1,4,5,8,12) else 0)
    yield 'three_combs',p
    # Recursive sparse brushes with alternating scale, branching and unary tails.
    p = [-1]
    def brush(r,m):
        base = len(p)
        extend(p,r,m)
        if m >= 12:
            for i in range(0,m,m//6):
                brush(base+i,m//6)
    brush(0,648)
    yield 'recursive_brush',p
    # Binary example of Fulek and Mitrovic, their Figure 3.
    p = [-1]
    v = 0
    for i in reversed(range(1,56)):
        j = extend(p,v,1)
        extend(p,j,i-1)
        for t in range(i-1):
            extend(p,j+t,1)
        v = extend(p,v,1)
    yield 'FM_R56',p


if __name__ == '__main__':
    for name,p in examples():
        rooted,halves,ops = solve(p)
        print(json.dumps(dict(name=name,parent=p,rooted=rooted,halves=halves,ops=ops)))
