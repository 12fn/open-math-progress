"""Produce Lean terms from the paper equations and integer witness.
Run in lean/. Only the two input columns (centre and correction data)
come from the search. Read the emitted polynomial list to audit the statement."""
from pathlib import Path
from itertools import combinations, combinations_with_replacement

def idx(j,e):
    return 2+20*j+2*edges.index(e)
edges=list(combinations(range(1,6),2))
weights=[0,0,1,1,2]
F=[[(1,1,1),(-3,0,0)]]
for a in range(3):
    block=[(u,v) for u,v in edges if (weights[u-1]+weights[v-1])%3==a]
    for j,k in combinations_with_replacement(range(len(block)),2):
        real=[]
        imag=[]
        for e in block:
            x,y=idx(j,e),idx(k,e)
            real.extend([(6,x,y),(6,x+1,y+1)])
            imag.extend([(1,x,y+1),(-1,x+1,y)])
        if j==0:
            target=[(9,-3),(6,0),(6,0)][a] if k==0 else [( -3,3),(0,0),(0,0)][a]
        else:
            b,c=[(1,-1),(4,-2),(-2,0)][a]
            target=(b+6*(j==k),c)
        F.append(real+[(-coef,0,t) for t,coef in enumerate(target) if coef])
        if j!=k:
            F.append(imag)
    if len(block)==3:
        for e in block:
            for delta in (0,1):
                F.append([(1,0,idx(j,e)+delta) for j in (1,2,3)]
                    +([(-1,1,idx(0,e)+delta)] if a==0 else []))
for j in range(4):
    for u,v in combinations(range(3,6),2):
        real=[]
        imag=[]
        for c,e,f in [(1,(1,2),(u,v)),(-1,(1,u),(2,v)),(1,(1,v),(2,u))]:
            x,y=idx(j,e),idx(j,f)
            real.extend([(c,x,y),(-c,x+1,y+1)])
            imag.extend([(c,x,y+1),(c,x+1,y)])
        F.extend([real,imag])
rows=[[10**24]+[0]*71]+[list(map(int,s.split())) for s in Path('../twelve.txt').read_text().splitlines()]
if len(rows)!=82 or any(len(r)!=72 for r in rows) or len(F)!=71:
    raise ValueError('data size')
def vec(entries):
    return '!['+', '.join(map(str,entries))+']'

with open('Witness.lean','w') as out:
    def emit(*s): print(*s,file=out)
    emit('''import Quad
namespace Lift
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def system : J → Poly := ![''')
    emit(',\n'.join('  '+str(p) for p in F)+']')
    emit('def center : Start :=',vec([r[0] for r in rows]))
    data = [sum((v+2**35) << (36*j) for j,v in enumerate(row[1:])) for row in rows]
    if not all(-2**35<=v<2**35 for r in rows for v in r[1:]):
        raise ValueError('entry exceeds encoding width')
    emit('def packed : I → ℕ :=',vec('0x'+format(r,'x') for r in data))
    emit('def right : Dir := fun i j => (((packed i >>> (36 * j.val)) % 2^36 : ℕ) : ℤ) - 2^35')
    emit('''theorem smallR : allFin (fun i => small (right i)) = true := by decide +kernel
theorem checked : allFin (fun j => valid center right j (system j)) = true := by decide +kernel

theorem good : Good center right system := good_of_check smallR checked
#print axioms Lift.good
end Lift''')
