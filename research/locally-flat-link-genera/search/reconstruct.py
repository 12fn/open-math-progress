from dual import *
def paths(L,h):
 seen=set()
 def go(M,k):
  q=reduce0(M)
  key=M.brief()
  if (key,k) in seen:return
  seen.add((key,k))
  yield M,q
  if k:
   for op,N in variants(M):
    for D,p in go(N,k-1):yield D,q+[op]+p
 yield from go(L,h)
def recover(name,op,b):
 L=get(ds[name]);K=apply(L,op)
 for M,q in paths(K,4):
  if M.size()>10: continue
  for bc in options(M,0,2,False):
   N=apply(M,bc)
   if N.linking():continue
   for D,p in paths(N,3):
    if D.size()==0:return [[6]+op]+q+[[6]+bc]+p
  try:N=apply(M,b)
  except (AssertionError,KeyError):continue
  if N.countComponents()!=2:continue
  for D,p in paths(N,4):
   if D.size()==0:return [[6]+op]+q+[[6]+b]+p
if __name__=='__main__':
 for filename in ['rib1.log','rib2.log']:
  for line in open(filename):
   if 'SUCCESS' not in line:continue
   name,rest=line.strip().split(' SUCCESS ')
   op=json.loads(rest.split('] ')[0]+']')
   b=json.loads(rest.split(') ')[-1])
   print(name,recover(name,op,b))
