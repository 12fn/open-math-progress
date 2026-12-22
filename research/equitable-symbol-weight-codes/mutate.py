"""Reject dimensions, range, row, pair and simplicity mutations without relying on asserts."""
from check import read,verify
from pathlib import Path
from itertools import combinations

def reject(tag,w,expected):
    try:
        verify(tag[0],int(tag[1:]),w)
    except ValueError as exc:
        if str(exc)==expected:return
        raise
    raise RuntimeError('accepted mutation '+tag+' '+expected)

for f in sorted(Path('cert').glob('*.txt')):
    tag=f.stem
    w=read(f)
    q=int(tag[1:])
    verify(tag[0],q,w)
    reject(tag,w[1:],"dimensions")
    old=w[0][0]
    w[0][0]=q
    reject(tag,w,"alphabet")
    w[0][0]=old
    # Change one coordinate while destroying a minimum frequency.
    i=next(i for i,v in enumerate(w[0]) if w[0].count(v)==len(w[0])//q)
    a=w[0][i]
    w[0][i]=(a+1)%q
    reject(tag,w,"row counts")
    w[0][i]=a
    # A 2 by 2 interchange leaves all column and word histograms intact.
    success=False
    for u,v in combinations(w,2):
        seen={}
        for i,(a,b) in enumerate(zip(u,v)):
            if a==b:continue
            if (b,a) in seen:
                j=seen[b,a]
                for k in [i,j]:u[k],v[k]=v[k],u[k]
                try: verify(tag[0],q,w)
                except ValueError as exc:
                    if str(exc)=="pair counts" or (tag[0]=="P" and str(exc)=="repeated block"):success=True
                for k in [i,j]:u[k],v[k]=v[k],u[k]
                if success:break
            seen[a,b]=i
        if success:break
    if not success:raise RuntimeError('no pair mutation '+tag)
    print(tag,'rejected dimension, alphabet, row and pair mutations')
reject('D31',read('cert/C31.txt'),'repeated block')
print('D31 rejected repeated blocks even with correct distances')
for f in sorted(Path('cert').glob('C*.txt')):
    if f.stem!='C31':
        reject('D'+f.stem[1:],read(f),'repeated block')
        print(f.stem,'rejected as a simple design')
