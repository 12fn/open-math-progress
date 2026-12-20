# Independent attainment checker (Opus audit). Direct definition: shifts over Z_v.
import sys, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cert')
spec = {6: (range(173,180), 9), 7: (range(163,168), 6)}
ok = True
for k,(vs,size) in spec.items():
    for v in vs:
        rows = [list(map(int, l.split())) for l in open(os.path.join(D, f'{v}.txt')) if l.strip()]
        words = [frozenset(r) for r in rows]
        e = []
        if len(words) != size: e.append(f'count {len(words)}')
        for r,w in zip(rows,words):
            if len(r)!=k or len(w)!=k: e.append(f'not k-subset {r}')
            if any(not (0<=x<v) for x in r): e.append(f'range {r}')
        maxauto = 0; maxcross = 0
        for i,A in enumerate(words):
            for j,B in enumerate(words):
                for t in range(v):
                    if i==j and t==0: continue
                    c = len(A & {(b+t)%v for b in B})
                    if i==j: maxauto=max(maxauto,c)
                    else: maxcross=max(maxcross,c)
        if maxauto>2 or maxcross>1: e.append(f'auto {maxauto} cross {maxcross}')
        # distance-set disjointness as a second view
        Ds=[{min((a-b)%v,(b-a)%v) for a in W for b in W if a!=b} for W in words]
        tot=sum(map(len,Ds)); un=len(set().union(*Ds))
        print(k, v, len(words), 'maxauto', maxauto, 'maxcross', maxcross, 'sum|D|', tot, 'union', un, 'floor(v/2)', v//2, 'minD', min(map(len,Ds)), 'FAIL '+';'.join(e) if e else 'OK')
        ok &= not e and tot==un
sys.exit(0 if ok else 1)
