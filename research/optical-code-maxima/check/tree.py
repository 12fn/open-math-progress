"""Check refutation DAGs from scratch, with exact integer arithmetic.

Needs no search code, solver, or Lean installation. A state records equations
x[a]-x[b]=x[c]-x[d]. Only the exceptional unordered edge {0,1} is single.
"""
import json
import math
import pathlib
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check(path, k, lengths):
    nodes = json.loads(path.read_text())
    labels = set(range(k))
    special = frozenset([0,1])
    seen = []

    def edge(i,j):
        return frozenset((i,j))

    def inspect(q):
        a,b,c,d = q
        require(all(type(i) is int and i in labels for i in q), 'index')
        # x[a]+x[d] = x[c]+x[b]. Each cross pair belongs to the block.
        left = tuple(sorted((a,d)))
        right = tuple(sorted((c,b)))
        require(set(left).isdisjoint(right), 'overlapping sums')
        require(a!=d or b!=c, 'reversal')
        return tuple(sorted((left,right))), {edge(i,j) for i in left for j in right}

    for S, rule in nodes:
        used = {special}
        blockset = set()
        for q in S:
            key, ends = inspect(q)
            require(used.isdisjoint(ends), 'occupied twice')
            used.update(ends)
            blockset.add(key)
        if rule[0] == 'branch':
            _,a,b,links = rule
            require(type(a) is int and type(b) is int and 0 <= a < b < k, 'branch indices')
            require(edge(a,b) not in used, 'already covered')
            # Find the entire set of possible new blocks. There is no search
            # ordering requirement on the supplied child pointers.
            missing = set()
            for c in labels - {a}:
                for d in labels - {c,b}:
                    if (c,d) == (b,a):
                        continue
                    key,ends = inspect((a,b,c,d))
                    if used.isdisjoint(ends):
                        missing.add(key)
            for j,perm in links:
                require(type(j) is int and 0 <= j < len(seen), 'reference')
                require(len(perm)==k and all(type(i) is int for i in perm)
                        and set(perm)==labels and set(perm[:2])==special, 'relabeling')
                mapped = {inspect([perm[i] for i in q])[0] for q in seen[j]}
                require(blockset <= mapped and len(mapped)==len(blockset)+1, 'wrong child')
                key, = mapped - blockset
                require(key in missing, 'wrong extension')
                missing.remove(key)
            require(not missing, 'missing cases')
        else:
            def verify_claim(claim):
                g,a,b,coeff = claim
                require(all(type(i) is int for i in [g,a,b,*coeff]) and g>=0 and
                        a in labels and b in labels and len(coeff)==len(S), 'claim format')
                total = [0]*k
                for n, (i,j,r,s) in zip(coeff,S):
                    total[i] += n
                    total[j] -= n
                    total[r] -= n
                    total[s] += n
                total[a] -= g
                total[b] += g
                require(not any(total), 'linear combination')
                return g,a,b

            if rule[0] == 'clash':
                _,claims = rule
                todo = set(lengths)
                for claim in claims:
                    g,a,b = verify_claim(claim)
                    require(a!=b, 'trivial difference')
                    todo = {v for v in todo if math.gcd(v,g)!=1}
                require(not todo, 'unresolved length')
            elif rule[0] == 'small':
                _,g,claims = rule
                require(type(g) is int and g>0, 'annihilator')
                require({verify_claim(c) for c in claims} == {(g,i,0) for i in labels}, 'span')
                for v in lengths:
                    require(2*math.gcd(g,v) < k*(k-1), 'subgroup too large')
            else:
                raise ValueError('bad opcode')
        seen.append(S)
    require(seen and seen[-1] == [], 'missing root')
    m = (k*(k-1)//2 + 1)//2
    require(2*m == k*(k-1)//2 + 1, 'parity')
    for v in lengths:
        require((v//2)//(m+1) == {6:9, 7:6}[k], 'capacity')
    print(f'weight {k}: {len(nodes)} nodes checked, folded support >= {m+1}')


if __name__ == '__main__':
    root = pathlib.Path(sys.argv[1] if len(sys.argv)>1 else 'cert')
    check(root/'upper6.json',6,range(173,180))
    check(root/'upper7.json',7,range(163,168))
