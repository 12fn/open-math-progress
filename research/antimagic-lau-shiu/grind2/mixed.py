"""Enlarge certificates with freely allocated block indices."""
import json
from pathlib import Path
from ranks import magic

def get(a,b,m):
    with open(Path(__file__).with_name('lab')/'mixed.jsonl') as src:
        for z in map(json.loads,src):
            B,M,A,L,e=z[:5]
            if b==B and m==M and a%A==0 and e==int(a//A%2==0):return z
    raise ValueError("not covered by mixed tables")

def three(a,b,m):
    _,_,A,L,e,G,R=get(a,b,m)
    p=b*(2*m+1);n=A*p//L;h=a//A
    for c in range(A):
        w=e*(-1)**c
        for l,(f,g,t) in enumerate(magic(h)):
            if w<0:f,g,t=h-1-g,h-1-f,h-1-t
            T=[f,g,t]+[l,h-1-l]*((b-3)//2)
            for i,z in enumerate(T):
                delta=w*((n+i)//2) if l>=h//2 and i<2 else 0
                def label(pos,negative,offset):
                    k=c*p+pos
                    rank=(R[k]+n-1)//2
                    return 1+G[k]*h*n+rank+offset+(h-1-z if negative else z)*n
                row=[label(i,False,delta)]
                for j in range(m):
                    for v in range(2):
                        pos=b+2*b*j+b*v+i
                        row.append(label(pos,j==0 or (j%2)^v,-delta if not j else 0))
                yield [(2*m+1)*a*b+1-x if m<2*b else x for x in row]
