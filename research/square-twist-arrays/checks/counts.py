"""Count sign assignments, stopping at the first order for each assignment.

Use the main proof's mesh generator. Collapse comparisons forced equal by
turns before branching. No code or data from the referee's programs.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from arrays import mirror


def solutions(mesh):
    # Signed identifiers for oriented comparisons and signs.
    ids = {p:i for i,p in enumerate(sorted(mesh.pairs),1)}
    bits = {p:i for i,p in enumerate(mesh.bits,len(ids)+1)}
    def lt(a,b):
        return ids[a,b] if a<b else -ids[b,a]
    parent = {}
    def root(x):
        while abs(x) in parent:
            x = parent[abs(x)] * (1 if x>0 else -1)
        return x
    def join(a,b):
        a,b = root(a),root(b)
        assert a != -b
        if a != b:
            parent[abs(a)] = b if a>0 else -b
    for (a,b),(p,t) in mesh.polarity.items():
        join(lt(a,b),t*bits[p])
    for a,b,c in mesh.tort:
        join(lt(a,c),lt(b,c))

    # Each triple must avoid the two directed cycles. Across two turns
    # the four cross comparisons must have even parity.
    forbidden = set()
    def exclude(*lits):
        s = frozenset(map(root,lits))
        if all(-x not in s for x in s):
            forbidden.add(s)
    for a,b,c in mesh.trip:
        for t in [-1,1]:
            exclude(t*lt(a,b),t*lt(b,c),t*lt(c,a))
    for a,b,c,d in mesh.tt:
        for i,j,k in product([-1,1],repeat=3):
            exclude(i*lt(a,c),j*lt(a,d),k*lt(b,c),-i*j*k*lt(b,d))
    watched = defaultdict(list)
    for s in forbidden:
        for x in s:
            watched[x].append(s - {x})

    def extend(state,x):
        todo = [x]
        new = state.copy()
        while todo:
            y = todo.pop()
            if -y in new:
                return None
            if y in new:
                continue
            new.add(y)
            for rest in watched[y]:
                free = rest - new
                if not free:
                    return None
                if len(free)==1:
                    todo.append(-next(iter(free)))
        return new

    sign_vars = sorted({abs(root(x)) for x in bits.values()})
    remaining = {abs(root(x)) for x in ids.values()} - set(sign_vars)
    remaining = sorted(remaining,key=lambda x:-len(watched[x]))
    variables = sign_vars + remaining
    def walk(pos,state):
        while pos<len(variables) and (variables[pos] in state or -variables[pos] in state):
            pos += 1
        if pos==len(variables):
            def below(a,b):
                return root(lt(a,b)) in state
            assert all(below(a,b)==(t*root(bits[p]) in state)
                       for (a,b),(p,t) in mesh.polarity.items())
            for cell in mesh.cells:
                wins = sorted(sum(below(a,b) for b in cell if a!=b) for a in cell)
                assert wins == list(range(len(cell)))
            for a,b,c in mesh.tort:
                assert below(a,c)==below(b,c)
            for a,b,c,d in mesh.tt:
                assert (below(a,c)==below(b,c)) == (below(a,d)==below(b,d))
            yield {p:root(x) in state for p,x in bits.items()}
            return
        for t in (1,-1):
            new = extend(state,t*variables[pos])
            if new is not None:
                for word in walk(pos+1,new):
                    yield word
                    if pos>=len(sign_vars):
                        return
    yield from walk(0,set())


def pair_tests(w):
    # At each internal link use the two perpendicular arms on the
    # short-side rectangle, and then those on the other side.
    second = True
    for (axis,i,j),sign in w.items():
        if min(i,j)<0:
            continue
        if axis=='H':
            arms = [[('V',i+t,j-b) for t in (0,1)] for b in (0,1)]
        else:
            arms = [[('H',i-1+b,j+t) for t in (0,1)] for b in (0,1)]
        if not all(e in w for side in arms for e in side):
            continue
        front,back = arms[::(-1)**(i+j)]
        if w[front[0]] == w[front[1]]:
            return False,False
        second &= all(w[u]!=sign or w[v]!=sign for u,v in zip(front,back))
    return True,second


if __name__=='__main__':
    d = F(5,2)
    for dx,dy,count,tests,bad in [
        ([d],[],32,32,0), ([F(9,4),d],[],72,80,0),
        ([d],[d],64,16,48), ([d,d],[d,d],1632,None,None)]:
        mesh,_ = mirror(dx,dy)
        words = list(solutions(mesh))
        assert len({tuple(w.values()) for w in words})==len(words)==count
        assert all(pair_tests(w)[0] for w in words)
        if tests is not None:
            passing = sum(pair_tests(dict(zip(mesh.bits,w)))[1]
                          for w in product([False,True],repeat=len(mesh.bits)))
            violations = sum(not pair_tests(w)[1] for w in words)
            print('%dx%d'%(len(dy)+1,len(dx)+1), 'passing both tests:',passing,'folds failing the second:',violations)
            assert (passing,violations)==(tests,bad)
        print('%dx%d:'%(len(dy)+1,len(dx)+1),len(words),'foldable assignments',flush=True)

    # The disjoint-pair tests do not make these sheets impossible.
    # For each sample, exhibit a witness and verify it above.
    for m,n,pitch,margin in [
            (1,2,'5/2','11/10'), (2,2,'5/2','11/10'),
            (2,2,'299/100','101/100'), (1,4,'5/2','11/10'),
            (3,3,'5/2','2'), (3,3,'29/10','11/10'), (2,4,'9/4','2'),
            (3,4,'5/2','2'), (4,4,'5/2','2')]:
        mesh,_ = mirror([F(pitch)]*(n-1),[F(pitch)]*(m-1),margins=(F(margin),)*4)
        assert pair_tests(next(solutions(mesh)))[0]
    print('A fold verified on each of nine short-pitch sheets through 4x4.')
