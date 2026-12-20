"""Enlarge arrays with blocks of unequal widths at b=3, m=11."""
from pathlib import Path
import json
from ranks import magic

def get(a):
    with open(Path(__file__).with_name('lab')/'widths.jsonl') as f:
        for data in map(json.loads,f):
            A,e=data[:2]
            if a%A==0 and e==int(a//A%2==0):return data
    raise ValueError('no variable-width array')

def three(a):
    A,e,W,G,R,S=get(a)
    h=a//A
    offset=[sum(W[:i]) for i in range(len(W))]
    for c in range(A):
        w=e*(-1)**c
        for l,(f,g,t) in enumerate(magic(h)):
            if w<0:f,g,t=h-1-g,h-1-f,h-1-t
            for i,z in enumerate((f,g,t)):
                def label(k,level,sign):
                    k+=69*c
                    block=G[k]
                    n=W[block]
                    d=sign*w*(n//2) if l>=h//2 and i<2 else 0
                    return offset[block]*h+n*level+(R[k]+n+1)//2+d
                row=[label(i,z,1)]
                for j in range(11):
                    for side in (0,1):
                        k=3+6*j+3*side+i
                        if j<3:row.append(label(k,h-1-z,-1))
                        else:row.append(label(k,l if S[48*c+k-21]>0 else h-1-l,0))
                yield row
