"""Optional census of unique recursive records in the original grind3 data."""
import ast
from collections import Counter
import sys
sys.path.insert(0,'../grind3')
import verify as v
for sub in ['bank','wide']:
 fn=sorted((v.here/sub).glob('*.gz'))
 print(sub,len(fn),Counter(int(p.stem.split('_')[1]) for p in fn),flush=True)
 keys,base,ops={},set(),set()
 for p in fn:
  R=[]
  for r in v.read(p):
   if len(r)==2:base.add(str(r));k=str(r)
   elif len(r)==3:k=str([R[r[0]],R[r[1]],r[2]]);ops.add(k)
   else:k=str([R[-1],r])
   R.append(keys.setdefault(k,len(keys)))
 print('unique base, joins, all, operations, bytes',len(base),len(ops),len(keys),sum(len(ast.literal_eval(r)[2]) for r in ops),sum(len(r) for r in keys),flush=True)
for sub in ['xs','bands','sevens']:
 rows=v.read(v.here/(sub+'.gz'))
 print(sub,len(rows),Counter(r[2] for r in rows),Counter(r[3] for r in rows),flush=True)
 print(rows[:2],flush=True)
