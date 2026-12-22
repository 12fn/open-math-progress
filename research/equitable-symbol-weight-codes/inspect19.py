"""Check every extra resolution on all 95 points and retest single-row capacity."""
from collections import Counter
from pathlib import Path
from obstruction import prove

original=[list(map(int,r.split())) for r in Path('near19.txt').read_text().splitlines()]
def parse(data):
    if len(data)!=90 or min(data)<0 or max(data)>=19:
        raise ValueError('format')
    classes=frozenset(tuple(data[i:i+5]) for i in range(0,90,5))
    if len(classes)!=18 or any(v[4] for v in classes):raise ValueError('normalization')
    return classes

def turn(v):
    a,b,c,d,e=v
    return tuple(7*x%19 for x in (a,d,b,c,e))

def check():
    seen=set()
    count=Counter()
    for line in Path('resolutions19.txt').read_text().splitlines():
        a=list(map(int,line.split()))
        classes=parse(a)
        if classes in seen or {turn(v) for v in classes}!=classes:raise ValueError('orbit')
        seen.add(classes)
        count[sum(turn(v)==v for v in classes)]+=1
        # Array row is x-v[layer]. Use exactly the first 76 columns of near19.txt.
        W=[row[:76]+[(point%19-v[point//19])%19 for v in classes] for point,row in enumerate(original)]
        prove(W)
        # One damaged vector per certificate.
        a[4]=1
        try:parse(a)
        except ValueError as e:
            if str(e)!='normalization':raise
        else:raise RuntimeError('accepted damaged vector')
    if count!={0:178,3:43}:raise ValueError('tally')
    positions=zip(*(r[76:] for r in original))
    example=frozenset(tuple((c[76]-c[j*19])%19 for j in range(5)) for c in positions)
    if example not in seen:raise ValueError('missing example')
    print('checked 221 simple completions, symmetry, row obstruction, sample inclusion and mutations')

check()
