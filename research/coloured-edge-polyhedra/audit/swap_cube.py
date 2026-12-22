# exhaustive: truncated cube, every octagon 1 red / 2 adjacent reds or colour-swapped; triangles not monochromatic
import json
M=json.load(open('mysolids.json')); F=[m['faces'] for m in M if m['kind']=='A' and sorted(map(len,m['faces']))==[3]*8+[8]*6][0]
E=lambda f:[frozenset((a,b)) for a,b in zip(f,f[1:]+f[:1])]
O=[E(f) for f in F if len(f)==8]; T=[E(f) for f in F if len(f)==3]
def run(swap):
    pats=[{i} for i in range(8)]+[{i,(i+1)%8} for i in range(8)]
    if swap: pats+=[set(range(8))-p for p in pats]
    cnt=0
    def go(k,c):
        nonlocal cnt
        if k==6: cnt+=1; return
        for p in pats:
            d=dict(c); ok=True
            for i,e in enumerate(O[k]):
                v=i in p
                if d.setdefault(e,v)!=v: ok=False;break
            if ok and all(len({d.get(e,None) for e in t})>1 or None in {d.get(e,None) for e in t} for t in T) and (swap or all(any(d.get(e,True) for e in t) for t in T)): go(k+1,d)
    go(0,{}); return cnt
print('plain colourings',run(False),'with per-face swap',run(True))
