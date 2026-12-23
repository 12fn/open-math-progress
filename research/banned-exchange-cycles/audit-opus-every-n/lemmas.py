"""Lemmas of section 6 with only the usable arcs that their statements ask for (n = 4, 5, 6)."""
import sys,time
from sat import *
n=int(sys.argv[1]); lim=float(sys.argv[2]); s=S(n)
w=lambda *c:[s.v(*c)]; no=lambda *c:[-s.v(*c)]; both=lambda *p:[e for a,b in p for e in ((a,b),(b,a))]
ring=[w(0,1),w(1,2),w(2,3),w(3,0)]; dia=s.usable(both((0,2),(1,3)))
T=[('Lemma 11a',[w(0,1),w(0,2),no(0,1,2)],'arc'),
 ('Lemma 11b',[w(0,1),w(0,2),no(1,2),w(0,2,1),no(0,1,2)]+s.usable([(1,2)]),0),
 ('Lemma 12',ring+dia+[no(0,2),no(1,3)],0),
 ('Lemma 12 with 1->3 not required usable',ring+s.usable([(0,2),(2,0),(3,1)])+[no(0,2),no(1,3)],0),
 ('Lemma 12 with no usability (expected: exists)',ring+[no(0,2),no(1,3)],0),
 ('Lemma 19',ring+dia+[[-s.v(*c) for c in s.cy if max(c)<4]],0),
 ('Statement 13 special case',[w(0,1),w(0,2),w(2,3),no(1,2),no(0,3),w(0,1,2),w(0,2,1),w(2,0,3),w(2,3,0)],0)]
for m in range(3,n):
    full=[[s.v(*c)] for c in s.cy if max(c)<m]; r=m; arcs=[e for t in range(m) for e in ((t,r),(r,t))]
    xs=[i+1 for i,c in enumerate(s.cy) if r in c and c[c.index(r)-1]<m and c[(c.index(r)+1)%len(c)]<m]
    T.append(('Lemma 15, |M|=%d'%m,full+s.usable(arcs)+[xs]+[[-s.v(*c) for c in s.cy if max(c)<=m]],0))
for nm,ex,k in T:
    if k=='arc': ex=ex+[[i+1 for i,c in enumerate(s.cy) if 0 in c and (1,2) in ca(c)]]
    print('n=%d'%n,nm,'->',s.search(ex,lim),'clauses',len(s.cl),flush=True)
