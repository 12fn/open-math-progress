"""Propose basis recipes. Only the Lean verifier needs to be trusted."""
from pathlib import Path
from functools import reduce
from operator import xor

def ones(x):
    return [i for i in range(x.bit_length()) if x>>i&1]

def derive(n):
    constant = 1<<(2*n)
    # Same order as Linear.equations. Keep the last variable as constant.
    eq = [1,2,1<<(n+1),1<<(n+2)]
    for offset,length,sg in [(0,n+1,0),(n+1,n-1,1)]:
        for j in range(length):
            eq.append((1<<(offset+j)) ^ (1<<(offset+length-1-j)) ^
                      (((j+n//2+sg)%2)*constant))
    for i in range(1,n//2):
        k=n-2*i
        eq.append(reduce(xor, ((1<<j) ^ (1<<(j+k)) for j in
                           [*range(i+1), *range(n+1,n+i)]), (i%2)*constant))
    pivots={}
    for idx,row in enumerate(eq):
        proof=1<<idx
        while row:
            j=ones(row)[0]
            if j not in pivots:
                pivots[j]=row,proof
                break
            other,how=pivots[j]
            row^=other
            proof^=how
    free=[i for i in range(2*n) if i not in pivots]
    assert 2*n not in pivots
    keys=free+[2*n]
    data=[]
    for j in range(2*n+1):
        row,proof=1<<j,0
        for key in sorted(pivots):
            if row>>key&1:
                other,how=pivots[key]
                row^=other
                proof^=how
        data.append(([keys.index(u) for u in ones(row)], ones(proof)))
    return free,data

for m in [32,36,40,44,52,*range(60,101,4)]:
    n=m//2
    f,r=derive(n)
    with Path(__file__).with_name(f'M{m}.lean').open('w') as out:
        print(f'''import Linear

namespace Seeds
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def basis{m} : List ℕ := {f}
def data{m} : Recipes := [''',file=out)
        print(',\n'.join('  '+str(v) for v in r)+']',file=out)
        print(f'''
theorem exclude{m} (a b : Word) : ¬ Seed a b {n} :=
  finite_check (by decide) (by decide) basis{m} data{m}
    (by decide +kernel) (by decide +kernel)

#print axioms exclude{m}
end Seeds''',file=out)
