"""Rebuild the certificate files of this repository by search, in the current directory. Not needed for the proofs."""
import json
from pathlib import Path
def source(module):
    d={'__name__':module}
    exec(Path(module+'.py').read_text(),d)
    return d
prefix=source('prefix')['prefix']
block=source('bulk')['block']
stack=source('stack')['stack']
for s in (1,3,5,7):
    E,O=block(s)
    with open(f'stride{s}.json','w') as f:
        json.dump(dict(even=E,odd=O,
                       closed=[prefix(r,s,True) for r in range(2*s+1,250)],
                       open=[prefix(r,s,False) for r in range(40,250)]),f,separators=(',',':'))
with open('seven.txt','w') as f:
    for t,(a,b) in enumerate(stack(7,2310,80000)):
        print(b,*(x-8*t for x in a),file=f)
for w,P,name in [(9,2310,'nine'),(11,4290,'eleven')]:
    a=stack(w,P,200000,w==9)
    with open(name+'.txt','w') as f:
        for t,(row,r) in enumerate(a):
            if w==9 and t==231:t=114
            print(r,*(x-(w+1)*t for x in row),file=f)
