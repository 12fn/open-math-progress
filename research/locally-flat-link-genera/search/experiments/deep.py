from reconstruct import *
from ribbon import det
import sys
def search(name,d,md):
 L=get(ds[name]);seen=set()
 for line in open('sigs.log'):
  nm,size,D,sig,op=line.split(' ',4)
  if nm!=name or int(size)>md or sig not in good:continue
  op=json.loads(op.split('] ')[0]+']')
  for M,q in paths(apply(L,op),1):
   if M.size()>int(size)+1 or M.knotSig() in seen:continue
   seen.add(M.knotSig());print(d,len(seen),M.size(),op,flush=True)
   for bc in options(M,d,3,False):
    N=apply(M,bc)
    if N.linking():continue
    T=R.Link(N);T.intelligentSimplify()
    if T.size():continue
    for C,p in paths(N,6):
     if C.size()==0:
      print('FOUND',name,[[6]+op]+q+[[6]+bc]+p,flush=True)
      return True
good={line.split()[3] for line in open('fm.log')}
name=sys.argv[1]
for d,md in [(0,15),(1,15),(2,14),(3,13)]:
 if search(name,d,md):break
