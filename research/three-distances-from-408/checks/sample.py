#!/usr/bin/env python3
"""Builds one full circle exactly as in the proof of Proposition 2 and writes it as text on standard output (pipe it into count).

usage: sample.py PLAN CIRCLE D r_1 ... r_e
PLAN: a file of plans/, for example plans/23.17.3.txt (f = 23, a = 17, e = 3).  CIRCLE: text file with a circle of order t = f*D.
D: 1, or a second factor from joins.txt.  r_i: orders of the cut-down groups, each with a row in rows.txt.
The result has order a*t + r_1 + ... + r_e. Written separately from the C++ builder."""
import os,sys
import numpy as np
from check_plans import read,check,join,orbit,label,rows,Field,HERE,need
name,ct,Dq=sys.argv[1],sys.argv[2],int(sys.argv[3]); ex=list(map(int,sys.argv[4:]))
check(name); f,a,e,F,D,par,cuts,img=read(name); k=a+e; t=f*Dq; P=join(F,D[:6],par); seqf=orbit(P)
need(len(ex)==e and all(r in rows and 17<=r<=t for r in ex),"orders of the cut-down groups")
xf,yf=np.arange(f*f)%f,np.arange(f*f)//f
if Dq>1:
    z=next(z for z in (list(map(int,l.split())) for l in open(os.path.join(HERE,"joins.txt"))) if z[0]**z[1]==Dq)
    p,ee=z[:2]; G=Field(p,z[2:2+ee]); d2=z[2+ee:8+ee]; seq2=orbit(join(G,d2,z[8+ee:]))
    d2=(d2+[s for s in range(Dq+1) if s not in d2])[:k]; need(len(d2)==k,"too many groups for this factor")
    lab2=np.array([label(G,d,np.arange(Dq*Dq)%Dq,np.arange(Dq*Dq)//Dq) for d in d2])
else: seq2=[0]; lab2=np.zeros((k,1),int)
lab1=np.array([label(F,d,xf,yf) for d in D])
# letters: (group, label x + f*x') -> number. A cut-down group keeps the prescribed labels (x,0) and the first others.
core=[set() for _ in range(k)]
for T,b,w in cuts:
    if T=='G': core[b]|=set(w)
    else:
        for g in w: core[g].add(int(lab1[g][b]))
number=-np.ones((k,t),int); n=0
for g in range(k):
    if g<a: keep=range(t)
    else: c=sorted(core[g]); keep=c+[x for x in range(t) if x not in core[g]][:ex[g-a]-len(c)]
    for x in keep: number[g][x]=n; n+=1
def find(v,pat):       # listed circle rotated so that W starts at 0, and the start of W'
    for w0 in rows[v]:
        for w in (w0,w0[::-1]):
            for i in range(len(w)):
                r=w[i:]+w[:i]; h=r[:6]
                if len(set(h))<6: continue
                for j in range(6,len(w)-5):
                    g=r[j:j+6]
                    if len(set(g))==6 and all((g[z]==h[pat[z]]) if pat[z]<6 else g[z] not in h for z in range(6)): return np.array(r),j
cache={}
def circle(v,pat):
    if (v,pat) not in cache: cache[v,pat]=find(v,pat)
    return cache[v,pat]
# main circle: blocks in the order of the counter (factor 0 fast, start at the zero state), each from its cut in W once around
cutat={b:i for i,(T,b,w) in enumerate(cuts) if T=='B'}; out=[]; marks=[]
for u in seq2:
    for s in seqf:
        pts=number[np.arange(k),lab1[:,s]+f*lab2[:,u]]; present=np.flatnonzero(pts>=0).tolist(); v=len(present)
        i=cutat.get(s) if u==0 else None; w=cuts[i][2] if i is not None else ()
        r,j=circle(v,tuple(min(g,6) for g in w) or (6,)*6)
        m={int(r[z]):z for z in range(6)}
        for z,g in enumerate(w): need(m.get(int(r[j+z]),g)==g,"window"); m[int(r[j+z])]=g
        used=set(m.values()); rest=[g for g in present if g not in used]
        tr=np.array([pts[m[c] if c in m else rest.pop()] for c in range(v)],np.int32)
        word=np.roll(tr[r],-3)
        if i is None: out.append(word)
        else: out.append(word[:j]); marks.append((len(out),i)); out.append(word[j:])   # the cut is in the middle of W'
piece={}                # piece[i]: from cut i to the next cut on its circle, and that cut
for q,(pos,i) in enumerate(marks):
    if q+1<len(marks): piece[i]=(out[pos:marks[q+1][0]],marks[q+1][1])
    else: piece[i]=(out[pos:]+out[:marks[0][0]],marks[0][1])
big=np.array(open(ct).read().split(),int)
for i,(T,g,w) in enumerate(cuts):
    if T!='G': continue
    size=t if g<a else ex[g-a]; c=big if g<a else np.array(rows[size][0]); need(len(c)==size*(size-1),"length of a group circle")
    c2=np.concatenate([c,c[:6]]); st=next(x for x in range(len(c)) if len(set(c2[x:x+6].tolist()))==6); c=np.roll(c,-st)
    m=-np.ones(size,np.int32); m[c[:6]]=[number[g][x] for x in w]; used=set(m[c[:6]].tolist())
    m[m<0]=[x for x in number[g].tolist() if x>=0 and x not in used]
    piece[i]=([np.roll(m[c],-3)],i)
i=start=img[0]; met=0; length=0
while True:             # after the piece that ends at cut j comes the piece that starts at cut A(j)
    parts,j=piece[i]; met+=1; w=np.concatenate(parts); length+=len(w)
    for z in range(0,len(w),500000): sys.stdout.write(' '.join(map(str,w[z:z+500000].tolist()))+' ')
    i=img[j]
    if i==start: break
sys.stdout.write('\n'); need(met==len(cuts),"more than one circle")
sys.stderr.write("order %d = %d*%d + %s, plan (%d,%d,%d), %d plots written\n"%(n,a,t,'+'.join(map(str,ex)),f,a,e,length))
