# Optional numerical discovery only. Run from project root.
import json
from range_base import np,roots
out=[]
for A in (8,10,17,101):
 for k in (390,395):
  for l in (32,37,40,425/10,44,45,46,47,48,49,52,56,60,66):
   b=l/100
   ph=np.array([roots(A,k/100,b,c)[0] for c in range(1,5)])
   pol=np.linalg.solve(np.vander(np.arange(1,5)**2),ph)
   grid=np.arange(20380,20681)
   vals=np.vander((grid/4000)**2,4)@pol
   valid=[int(i) for i,c in zip(grid,vals) if np.all(np.isreal(np.roots(c[::-1]))) and (np.real(np.roots(c[::-1]))>0).all()]
   if valid and len(valid)!=valid[-1]-valid[0]+1: print('split!',A,k,l,valid)
   out.append([A,k,int(10*l)]+([valid[0],valid[-1]] if valid else []))
print('nonempty',sum(len(row)>3 for row in out))
open('slices-generated.json','w').write('[\n'+',\n'.join(map(str,out))+'\n]\n')
