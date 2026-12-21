"""Emit untrusted Lean witnesses from search.py. Run from the project root."""
from pathlib import Path
import sys
sys.path.insert(0,'.')
from search import board, frames, bfs, rot

def pack(values,width=12):
    x=0
    for digit in reversed(values):
        assert 0<=digit<1<<width
        x=(x<<width)+digit
    return hex(x)

def move(keys,image):
    old=frames()
    third={rot(t,k)[:2]:rot(t,k)[2] for t in old for k in range(3)}
    m=dict(enumerate(image))
    for _ in range(12):
        for (a,b),c in third.items():
            if a in m and b in m:
                m[c]=third[m[a],m[b]]
    frame={rot(t,k):(f,k) for f,t in enumerate(old) for k in range(3)}
    ids={t:a for a,t in enumerate(keys)}
    def transform(f,t):
        g,k=frame[tuple(m[a] for a in old[f])]
        return ids[g,rot(t,-k)]
    p=[transform(*z) for z in keys]
    return p,[p.index(x) for x in range(len(p))]

def generate(i,j):
    keys,nb=board(i,j)
    def order(x):
        f,(_,b,c)=keys[x]
        return (f,i*b-j*c,j*b+(i+j)*c)
    perm=sorted(range(len(keys)),key=order)
    inv={v:k for k,v in enumerate(perm)}
    keys=[keys[v] for v in perm]
    nb=[[inv[w] for w in nb[v]] for v in perm]
    n=len(keys)
    moves=[move(keys,t) for t in [(1,2,0),(2,1,6)]]
    rank=[None]*n
    roots=[]
    for v in range(n):
        if rank[v] is not None: continue
        roots.append(v)
        rank[v]=0
        queue=[v]
        for x in queue:
            for p,_ in moves:
                if rank[p[x]] is None:
                    rank[p[x]]=rank[x]+1
                    queue.append(p[x])
    rows={s:bfs(nb,s) for s in roots}
    D=max(map(max,rows.values()))
    src=next(s for s,d in rows.items() if max(d)==D)
    dst=rows[src].index(D)
    ns=f'G{i}_{j}'
    large=(i,j)==(2,10)
    file='Packed' if large else ns
    with open(f'lean/{file}.lean','w') as fp:
        def emit(*args): print(*args,file=fp)
        emit('import Geometry\nnamespace Fullerene.'+ns)
        emit('set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 200000')
        emit('def g := compact',n,*[pack(c) for c in zip(*nb)])
        if not large: emit(f'theorem geometry : same (goldberg {i} {j}) g = true := by decide +kernel')
        emit('def rank : Nat :=',pack(rank))
        emit('def moves : List (Nat × Nat) := ['+',\n'.join(f'({pack(p)}, {pack(q)})' for p,q in moves)+']')
        emit('def roots : List Nat :=',roots)
        emit('theorem covered : cover g rank moves roots = true := by decide +kernel')
        for s,d in rows.items():
            emit(f'def row{s} : Nat :=',pack(d,8))
            emit(f'theorem t{s} : From g {D} {s} := tree_ok (row := row{s}) (by decide +kernel)')
        emit(f'theorem lower : barrier g {D} {src} {dst} row{src} = true := by decide +kernel')
        name='packed' if large else 'result'
        graph='g' if large else f'(goldberg {i} {j})'
        emit(f'theorem {name} : Diameter {graph} {D} := by')
        if not large: emit('  apply transfer geometry')
        emit('  refine certify covered ?_ lower\n  intro x h\n  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at h')
        emit('  rcases h with '+'|'.join('rfl' for _ in roots))
        for s in roots: emit(f'  · exact t{s}')
        emit(f'end Fullerene.{ns}\n#print axioms Fullerene.{ns}.{name}')
if __name__=='__main__':
    for pair in [(1,2),(2,4),(1,4),(2,6),(1,5),(2,7),(3,6),(1,6),(2,10)]:
        generate(*pair)
