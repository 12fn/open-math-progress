from relations import *
from collections import Counter
import sys
def limits(i):
 a,b=slabs[i]
 if i==0:a=Q(0)
 if i==4:b=Q(47,100)
 if i==5:a,b=Q(1057,1000),Q(1071,1000)
 return a,b
def intervals(i):
 x=scaled_x(i,box(*limits(i)))
 assert x.norm()<=S
 return x
def scan(i):
 counts=Counter();ranges={}
 def dive(x,l=0):
  assert l<=40,(i,x)
  def cut():
   t=(x.l+x.h)//2
   dive(B(x.l,t),l+1)
   dive(B(t,x.h),l+1)
  if l<4:return cut()
  try:data,modes=el(i,x)
  except AssertionError:return cut()
  e,F,M,Mp,W=data
  if any(m[5]==0 for m in modes):return cut()
  v,w=modes[0][0],modes[1][0]
  if i==0:
   if not checklow(i,x,modes):return cut()
   rel=[]
  else:
   rel=[j for j,h in enumerate((T3(v)-w,T3(w)-v,v+w)) if h.sign()==0]
  if len(rel)>1 or (not v.sign() and not w.sign()):return cut()
  d,f=[m[-1] for m in modes]
  A,B0,C=abc(W,modes)
  if (4*A*C-B0.sq()).sign()!=-1:return cut()
  if rel:
   if not (v.sign() and w.sign() and d.sign() and f.sign() and (v+1).sign()==1):return cut()
   try:
    bracket=valid(i,x,rel[0])
    assert bracket
   except AssertionError:return cut()
   key=rel[0]
   counts[key]+=1
   if key!=2:
    print('  harmonic',i,key,'x',x.short(12),'k',bracket.short(12))
   if key not in ranges:ranges[key]=[]
   row=ranges[key]
   if row and row[-1].h==x.l:row[-1]=row[-1].join(x)
   else:row.append(x)
   return
  s,t=2*A*f-B0*d,2*C*d-B0*f
  if not v.sign() or not w.sign():
   # a quarter resonance might affect the companion's self coefficient
   if not (v.sign() or t.sign()) or not (w.sign() or s.sign()):return cut()
   counts['quarter']+=1
  else:counts['ordinary']+=1
 dive(intervals(i))
 print('slab',i,counts,flush=True)
 for j,rs in ranges.items():
  for x in rs:
   print('potential relation',i,j,x,flush=True)
 return limits(i),sum(counts.values())
if __name__=='__main__':
 for i in list(map(int,sys.argv[1:])) or range(6):scan(i)
