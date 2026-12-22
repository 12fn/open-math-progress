"""Independent direct checker. No search imports or third party dependencies."""
import json
from itertools import product, combinations
from pathlib import Path

def require(test, why):
    if not test:
        raise ValueError(why)

def check(rows):
    n = [1,1,1,1,1,4,17,19]
    q = 1292
    ref = [93,161,313,320,405,323,76,68]
    def score(c,w):
        return sum(x*y for x,y in zip(c,w))
    require(type(rows) is list and len(rows)==32, 'count')
    for w in rows:
        require(type(w) is list and len(w)==8 and
                all(type(a) is int and a>=0 for a in w), 'row')
        require(score(n,w)==5168,'total')
    found = set(map(tuple,rows))
    require(len(found)==32,'duplicate')
    for i,j in combinations(range(5),2):
        v = [92,160,313,320,405,323,76,68]
        v[i]+=1
        v[j]+=1
        require(tuple(v) in found,'missing increment pair')

    # Store the game independently of the candidate list.
    game = {c:score(c,ref)>=q for c in product(*(range(k+1) for k in n))}
    require(len(game)==57600,'coverage')
    for w in rows:
        for c,winning in game.items():
            if (score(c,w)>=q)!=winning:
                raise ValueError(f'changed outcome {c} in {w}')
    # Recompute the adjacent witnesses and the interval table printed in the proof.
    order = sorted(range(8),key=ref.__getitem__)
    witnesses = [(0,8,9,1220),(0,6,11,1204),(0,0,17,1156),(0,0,15,1020),
                 (0,3,11,976),(3,0,0,969),(0,0,14,952)]
    for (x,y,z,r),i,j in zip(witnesses,order,order[1:]):
        require(x<4 and y<17 and z<19 and score((x,y,z),ref[5:])==r and
                r+ref[i]<q<=r+ref[j],'swap table')
    pairs = 0
    for i,j in combinations(range(8),2):
        for c,winning in game.items():
            if c[i] and c[j]<n[j]:
                d = list(c)
                d[i]-=1
                d[j]+=1
                if game[tuple(d)]!=winning:
                    pairs+=1
                    break
        else:
            raise ValueError(f'merged types {i},{j}')
    require(pairs==28,'pair count')

    # Inputs to the inequality proof and equality case.
    for group in (range(5),[5],[6],[7]):
        c = tuple(k if i in group else 0 for i,k in enumerate(n))
        require(game[c] and score(c,ref)==q,'partition')
    loss = (0,0,0,0,0,1,2,12)
    require(not game[loss] and score(loss,ref)==q-1,'loss')
    require(all(ref[i]*n[i]==q for i in (5,6,7)),'denominators')
    # Given the equality case, derive necessary bounds directly from game bits.
    bounds = []
    for i in range(5):
        lo,hi = 0,q
        for c,win in game.items():
            if sum(c[:5])==c[i]==1:
                cut = q-score(c[5:],ref[5:])
                if win:
                    lo = max(lo,cut)
                else:
                    hi = min(hi,cut-1)
        bounds.append((lo,hi))
    require(bounds==[(92,93),(160,161),(312,315),(320,322),(404,407)],'box')
    anchors = [((0,14,2),(2,1,7)),((0,14,1),(2,1,6)),((0,12,1),(0,3,11)),
               ((0,11,2),(3,0,0)),((0,9,3),(0,0,13))]
    for i,(left,right) in enumerate(anchors):
        bits = tuple(int(j==i) for j in range(5))
        require(game[bits+left] and not game[bits+right] and
                (q-score(left,ref[5:]),q-1-score(right,ref[5:]))==bounds[i],'interval table')
    ranges = [range(a,b+1) for a,b in bounds]
    require(len(list(product(*ranges)))==192,'box volume')
    box = {v+tuple(ref[5:]) for v in product(*ranges)
           if sum(v)==q}
    require(len(box)==34,'box count')
    for i,z,cap in [(0,13,407),(1,12,475)]:
        c = tuple(int(j in (i,2)) for j in range(5))+(0,0,z)
        require(not game[c] and q-1-z*68==cap,'pair cut')
        box = {w for w in box if w[i]+w[2]<=cap}
    require(found==box,'completeness')
    return 'PASS: 57600 profiles x 32 rows, 28 swaps, 10 increment pairs, lower-bound inputs and exact box enumeration'

if __name__=='__main__':
    print(check(json.loads(Path(__file__).with_name('certificate.json').read_text())))
