"""Convert an exploratory policy to a compact integer witness."""
from decimal import Decimal
import sys

def pack(src, dst, p, scale=10**13):
    rows = []
    for line in open(src):
        i, mask, v, *edges = line.split()
        w = max(1, int(Decimal(v)*scale))
        rows.append((int(i), int(mask), w, list(map(int, edges))))
    idx = {i: j for j, (i, *_) in enumerate(rows, start=1)}
    idx[0] = 0
    weights = [0]+[w for i,mask,w,ch in rows]
    table = []
    for i, mask, w, ch in rows:
        targets = iter(ch)
        a = [0 if mask >> (m//2) & 1 else idx[next(targets)] for m in (0,1,2,3,5,8,9,10,11)]
        assert not any(targets)
        table.append((mask,a))
    # Lift tiny weights, including on states with no continuations.
    for _ in range(100):
        changed = False
        for j, (_,a) in enumerate(table, start=1):
            s = sum(weights[k] for k in a)
            if 10**12*s > p*p*weights[j]:
                weights[j] = (10**12*s+p*p-1)//(p*p)
                changed = True
        if not changed:
            break
    else:
        raise ValueError("insufficient slack")
    with open(dst,'w') as f:
        for j,(mask,a) in enumerate(table, start=1):
            print(hex(mask),weights[j],*a,file=f)

if __name__ == '__main__':
    pack(sys.argv[1],sys.argv[2],int(sys.argv[3]))
