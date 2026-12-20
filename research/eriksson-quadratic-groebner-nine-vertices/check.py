"""Standalone proof checker. Python 3.10+ standard library, integer arithmetic."""
from itertools import permutations, combinations, product
import json
from pathlib import Path
import sys


def require(p, why):
    if not p:
        raise ValueError(why)


def integer_row(row, length=None):
    require(type(row) is list and (length is None or len(row)==length)
            and all(type(x) is int for x in row), 'malformed integer row')


def inverse_images(tree):
    # Vertex labels are bits, root is the most significant bit.
    forks = [(8,7,6), (7,5,4)]
    if tree == "comb":
        forks += [(5,3,2), (3,1,0)]
    elif tree == "fork":
        forks += [(5,3,2), (4,1,0)]
    elif tree == "split":
        forks += [(6,3,2), (5,1,0)]
    else:
        raise ValueError("unknown tree")
    words = {}
    for word in range(512):
        labels = []
        for root,u,v in forks:
            for child in (u,v):
                labels.append(((word >> root) & 1, (word >> child) & 1))
        key = tuple(labels.count(pair) for pair in product([0,1],repeat=2))
        words.setdefault(key, []).append(word)
    return words


def determinant(columns):
    # Leibniz formula for square matrices of order at most four.
    z = 0
    for order in permutations(range(len(columns))):
        x = 1
        for i,j in enumerate(order):
            x *= columns[i][j] * (-1)**sum(k>j for k in order[:i])
        z += x
    return z


def lattice_test(base):
    # Cramer on an invertible minor followed by substitution in ALL rows.
    d = len(base)
    for J in combinations(range(4), d):
        square = [[v[j] for j in J] for v in base]
        den = determinant(square)
        if den:
            break
    else:
        raise ValueError('dependent free columns')

    def contains(target):
        coeff = []
        for i in range(d):
            matrix = square.copy()
            matrix[i] = [target[j] for j in J]
            q,r = divmod(determinant(matrix), den)
            if r:
                return False
            coeff.append(q)
        return all(sum(u*v[j] for u,v in zip(coeff, base))==target[j]
                   for j in range(4))
    return contains


def verify_chart(A, W, F, B, form):
    cost = [form[4]*w+sum(x*y for x,y in zip(form[:4],a)) for w,a in zip(W,A)]
    require(form[4]>0 and min(cost)>=0 and
            {i for i,c in enumerate(cost) if not c}==set(F), "invalid supporting form")
    belongs = lattice_test([A[i] for i in F])
    cap = sum(cost[i] for i in B)
    delta = [sum(A[i][j] for i in B) for j in range(4)]
    remaining = [i for i,c in enumerate(cost) if 0<c<=cap]
    goal = [int(i in B) for i in remaining]
    trials = hits = 0

    def visit(at, budget, diff, counts):
        nonlocal trials, hits
        if at==len(remaining):
            trials += 1
            if belongs(diff):
                require(goal==counts, 'competing outside multiset')
                hits += 1
            return
        i = remaining[at]
        for r in range(budget//cost[i]+1):
            visit(at+1,budget-r*cost[i],[x-r*y for x,y in zip(diff,A[i])], counts+[r])

    visit(0,cap,delta,[])
    require(hits==1, 'missing target')
    return trials


def printed_parents(prose,name):
    parents = next(l.split('|')[2].strip() for l in prose.splitlines()
                   if l.startswith('| '+name.capitalize()+' |') and l.count('|')==3)
    p = list(map(int,parents.split()))
    require(len(p)==8 and all(0<=j<i for i,j in enumerate(p,1)), 'parent array')
    require(all(p.count(i) in (0,2) for i in range(9)), 'tree not full')
    return p


def check_shapes(prose):
    # Canonical rooted type = sorted tuple of the child types, () for a leaf.
    def rooted(p,i=0):
        return tuple(sorted(rooted(p,j) for j,a in enumerate(p,1) if a==i))
    shapes = [{()}]
    for m in range(1,5):
        shapes.append({tuple(sorted((u,v))) for j in range(m)
                       for u in shapes[j] for v in shapes[m-1-j]})
    displayed = {rooted(printed_parents(prose,t)) for t in ('comb','fork','split')}
    require(displayed==shapes[4] and len(displayed)==3, 'incomplete shape list')


def verify(name, obj, prose=None):
    require(type(obj) is dict and set(obj)=={'columns','reductions','charts'}
            and all(type(x) is list for x in obj.values()), 'bad schema')
    words = inverse_images(name)
    for row in obj['columns']:
        integer_row(row, 5)
    A = [tuple(row[:4]) for row in obj['columns']]
    W = [row[4] for row in obj['columns']]
    n = len(A)
    require(len(words)==n and set(words)==set(A), 'incorrect column set')
    require(A==sorted(A,key=lambda a:(a[0]+a[1],a[0],a[2])), 'wrong column order')
    require(min(W)>0, 'nonpositive weight')
    bad = set()
    for row in obj['reductions']:
        integer_row(row,4)
        i,j,k,l = row
        require(0<=i<=j<n and 0<=k<=l<n and (i,j) not in bad, 'invalid pair')
        require(all(a+b==c+d for a,b,c,d in zip(A[i],A[j],A[k],A[l])), 'wrong image')
        require(W[i]+W[j]>W[k]+W[l], 'no strict decrease')
        bad.add((i,j))
    good = {(i,j) for i in range(n) for j in range(i,n)}-bad
    require(all(tuple(row[2:]) in good for row in obj['reductions']), 'unreduced tail')
    require(len(good)==len({tuple(x+y for x,y in zip(A[i],A[j])) for i,j in good}),
            'pair minima not unique')

    neighbors = [{j for j in range(n) if i!=j and (min(i,j),max(i,j)) in good}
                 for i in range(n)]
    # Bron-Kerbosch with pivot, simple graph.
    def maximal(R,P,X):
        if not P and not X:
            yield frozenset(R)
            return
        u = max(P|X,key=lambda j:len(neighbors[j] & P))
        for v in P-neighbors[u]:
            yield from maximal(R|{v}, P & neighbors[v], X & neighbors[v])
            P.remove(v)
            X.add(v)

    needed = set(maximal(set(),set(range(n)),set()))
    cases = 0
    for chart in obj['charts']:
        require(type(chart) is list and len(chart)==3, 'chart shape')
        F,B,form = chart
        integer_row(F)
        integer_row(B)
        integer_row(form,5)
        C = frozenset(F+B)
        require(len(C)==len(F)+len(B) and C in needed, 'invalid or duplicate clique')
        needed.remove(C)
        require(set(F)=={i for i in C if (i,i) in good}, 'wrong free set')
        cases += verify_chart(A,W,F,B,form)
    require(not needed, 'uncovered maximal clique')
    linear = sum(len(w)-1 for w in words.values())
    if prose is not None:
        p = printed_parents(prose,name)
        for a, fiber in words.items():
            for u in fiber:
                bits = f'{u:09b}'
                edges = [bits[j]+bits[i] for i,j in enumerate(p,1)]
                require(tuple(edges.count(e) for e in ('00','01','10','11'))==a,
                        'parent array mismatch')
        if name=='comb':
            require([0,3,1,2] in obj['reductions'] and W[0]+W[3]==102 and W[1]+W[2]==88,
                    'worked reduction')
            F,B,form = obj['charts'][6]
            require([F,B,form]==[[0,13,18,31],[12],[20,-16,71,-35,4]], 'worked chart')
            require(abs(determinant([A[i] for i in F]))==32, 'worked determinant')
            costs = [20*a-16*b+71*c-35*d+4*w for a,b,c,d,w in obj['columns']]
            require([(i,v) for i,v in enumerate(costs) if 0<v<=14]==[(12,14),(36,4)],
                    'worked budget')
            require([(A[i][0]+A[i][1]+2*A[i][2])%4 for i in F+[36,12]]==[0,0,0,0,0,2],
                    'worked congruence')
        table = prose.split('**'+name.capitalize()+'**\n\n')[1].split('\n\n')[0]
        require(list(map(int,table.split()))==W, 'printed weights')
        line = next(l for l in prose.splitlines()
                    if l.startswith('| '+name.capitalize()+' |') and l.count('|')==7)
        recorded = [int(s.replace(',','')) for s in line.split('|')[2:-1]]
        require([n,linear,len(bad),len(obj['charts']),cases]==recorded, 'printed counts')
    return (f'{name} OK  columns {n}, maximum weight {max(W)}, '
            f'linear {linear}, quadratic {len(bad)}, '
            f'charts {len(obj["charts"])}, outside multisets {cases}')


if __name__=='__main__':
    args = [a for a in sys.argv[1:] if a!='--proof']
    directory = Path(args[0]) if args else Path("certificates")
    prose = Path('proof.md').read_text() if '--proof' in sys.argv else None
    if prose is not None:
        check_shapes(prose)
        print('All three rooted shapes covered')
    for name in ['comb','fork','split']:
        obj = json.loads((directory/(name+".json")).read_text())
        print(verify(name,obj,prose))
        if prose is not None:
            from expand import expanded
            full = '\n'.join(expanded(name,obj,inverse_images(name)))+'\n'
            require(full==Path('bases',name+'.txt').read_text(), 'expanded basis differs')
            print(f'  {name} printed data and full basis OK')
