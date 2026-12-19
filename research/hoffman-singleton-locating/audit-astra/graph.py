"""Edge generation by matching 5+5 cycles and an independent 7-colour check."""
from itertools import combinations, product
from pathlib import Path

V = range(50)
# Alternate between levels in two banks. Vertex (i,j,t) has id 10*j+2*i+t.
def vertex(i, j, t):
    return 10*(j%5) + 2*i + t
N = [set() for _ in V]
def join(u,v):
    assert u != v and v not in N[u]
    N[u].add(v)
    N[v].add(u)
index = [None]*50
for i,j in product(range(5),repeat=2):
    for t in (0,1):
        u = vertex(i,j,t)
        join(u,vertex(i,j+1,t))
        index[u] = 25*t+5*i+((t+1)*j)%5
    # For each line vertex add one edge into every point cycle.
    for x in range(5):
        join(vertex(i,j,1),vertex(x,2*j+i*x,0))
E = [(v,w) for v in V for w in sorted(N[v]) if v<w]
assert len(E)==175 and sorted(index)==list(V)
def witness():
    data=Path('../seven.txt').read_text().split()
    assert len(data)==10 and all(len(row)==5 for row in data)
    return [int(''.join(data)[i]) for i in index]
def check():
    assert len(N)==50 and all(len(row)==7 for row in N)
    # Floyd-Warshall, no diameter assumption.
    D=[[0 if u==v else 1 if v in N[u] else 100 for v in V] for u in V]
    for w,u,v in product(V,repeat=3):
        D[u][v]=min(D[u][v],D[u][w]+D[w][v])
    assert max(map(max,D))==2
    assert all(len(N[u]&N[v])==(0 if v in N[u] else 1)
               for u,v in combinations(V,2))
    assert all(vertex(0,i+1,0) in N[vertex(0,i,0)] for i in range(5))
    print('50 vertices, degree 7, 175 edges, diameter 2, girth 5 (no triangles or 4-cycles, witness 0 10 20 30 40)')
    f=witness()
    K=range(7)
    assert set(f)==set(K) and all(f[x]!=f[y] for x,y in E)
    classes=[[u for u in V if f[u]==i] for i in K]
    print('Proper and onto. Class sizes', *map(len,classes))
    codes=[tuple(min(D[u][v] for v in C) for C in classes) for u in V]
    words=[(f[u],frozenset(map(f.__getitem__,N[u]))) for u in V]
    assert len(set(codes))==len(set(words))==50
    print('50 distinct distance vectors and 50 distinct (colour, neighbourhood set) pairs')
    print('id supplied_id colour neighbour_set distances')
    for v,(i,s) in enumerate(words):
        assert codes[v]==tuple(0 if j==i else 1 if j in s else 2 for j in K)
        print(v,index[v],i,''.join(map(str,sorted(s))),''.join(map(str,codes[v])))
    pairs={tuple(sorted((a,a^15))) for a in range(16)}
    assert len(pairs)==8 and all(a!=b and a&b==0 for a,b in pairs)
    print('Complement pairs:',sorted(pairs),'5 * 8 = 40 < 50')
    Path('graph.txt').write_text(''.join(f'{u} {v}\n' for u,v in E))
if __name__=='__main__':
    check()
