"""Independent certificate verifier. Python 3.10+, standard library.
No solver imports. Use labelled counting, path distances and quartet tests.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod
import sys

def require(test, msg):
    if not test:
        raise ValueError(msg)

def parse(word, n, anonymous):
    graph = [[] for _ in range(2*n-2)]
    internal = n
    leaves = []
    tokens = iter(word)
    def node(top):
        nonlocal internal
        c = next(tokens, '')
        if c == '(':
            u = internal
            internal += 1
            require(u < len(graph), 'too many nodes')
            for _ in range(3 if top else 2):
                v = node(False)
                graph[u].append(v)
                graph[v].append(u)
            require(next(tokens, '') == ')', 'wrong arity')
            return u
        require(not top and len(c)==1, 'expected branch')
        if anonymous:
            require(c == 'x', 'host alphabet')
            v = len(leaves)
        else:
            v = ord(c)-ord('a')
        require(0 <= v < n and not graph[v], 'bad or repeated label')
        leaves.append(v)
        return v
    node(True)
    require(not next(tokens,'') and internal == len(graph)
            and sorted(leaves)==list(range(n)), 'wrong size or trailing text')
    return graph

def key_and_group(t, n):
    # For a fixed internal root, count permutation choices at every fork.
    @cache
    def rooted(v, parent):
        if v < n:
            return 'o',1
        children = [rooted(u,v) for u in t[v] if u!=parent]
        codes = sorted(code for code,_ in children)
        count = prod(m for _,m in children)
        for k in Counter(codes).values():
            count *= factorial(k)
        return '['+''.join(codes)+']', count
    roots = [rooted(v,None) for v in range(n,len(t))]
    key = min(code for code,_ in roots)
    return key, sum(m for code,m in roots if code==key)

def distances(t,n):
    d = []
    for i in range(n):
        row = [-1]*len(t)
        row[i] = 0
        q = [i]
        for u in q:
            for v in t[u]:
                if row[v] < 0:
                    row[v] = row[u]+1
                    q.append(v)
        d.append(row[:n])
    return d

def check_pair(t,u,n):
    d = distances(t,n)
    e = distances(u,n)
    # Grows only sets with no discordant quartet. A quartet is tested
    # when its last label arrives, using the two rows at its first pair.
    def visit(chosen, start):
        if len(chosen)==6:
            raise ValueError('agreement on '+str(chosen))
        for x in range(start,n-5+len(chosen)):
            for i,j,k in combinations(chosen,3):
                a,b,c = d[i][j]+d[k][x],d[i][k]+d[j][x],d[i][x]+d[j][k]
                p,q,r = e[i][j]+e[k][x],e[i][k]+e[j][x],e[i][x]+e[j][k]
                if (a<b)!=(p<q):
                    break
                if (b<c)!=(q<r):
                    break
            else:
                visit(chosen+(x,),x+1)
    visit((),0)

def check(n, path, classify=False):
    positives = []
    mass = 0
    seen = set()
    with open(path, encoding='ascii') as data:
        for line,row in enumerate(data,1):
            try:
                left,right = row.split()
                t = parse(left,n,True)

                code,group = key_and_group(t,n)
                require(code not in seen, 'duplicate shape')
                seen.add(code)
                require(factorial(n)%group==0,'nonintegral orbit')
                mass += factorial(n)//group
                if classify and right == '*':
                    positives.append(left)
                else:
                    check_pair(t,parse(right,n,False),n)
            except ValueError as error:
                raise ValueError(f'row {line}, {error}') from None
    target = prod(range(3,2*n-4,2))
    require(mass==target, f'incomplete mass {mass}, expected {target}')
    if classify:
        import subprocess
        require(n == 19 and len(positives)==8, 'wrong number of positive shapes')
        subprocess.run(['./positive'], input=''.join(s+'\n' for s in positives),text=True,check=True)
    print(f'OK n={n}  shapes={len(seen)}  labelled={mass}')

if __name__ == '__main__':
    check(int(sys.argv[1]), sys.argv[2], sys.argv[3:] == ['--classify'])
