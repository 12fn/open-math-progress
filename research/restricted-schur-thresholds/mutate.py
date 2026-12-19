"""Mutate certificates in memory. The same independent checker must reject each."""
from pathlib import Path
import json
import check
def reject(fn,*args):
    try:fn(*args)
    except check.Invalid:return
    raise RuntimeError('mutation accepted')
check.check(Path('cert'))
for path in sorted(Path('cert').glob('*-*.json')):
    l,k=map(int,path.stem.split('-'))
    obj=json.loads(path.read_text())
    x=obj
    while x[0]!=2:x=x[-1]
    x.pop()
    reject(check.tree,l,k,obj)
    obj=json.loads(path.read_text())
    x=obj
    while x[0]==2 or len(x)>k+1:x=x[-1]
    x[0]=1-x[0]
    reject(check.tree,l,k,obj)
p=json.loads(Path('cert/polynomials.json').read_text())
p['1,6,1'][2][0][-1]+=1
reject(check.polynomial,p)
print("Rejected missing branches and false leaf colours in every case, and a wrong coefficient.")
lines=Path('cert/starts.txt').read_text().splitlines()
lines[16]='19 20'
reject(check.starts,lines)
print("Rejected the corrupted threshold table.")
