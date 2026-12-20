"""Show which intended mixed-template test cases hit a different record."""
import sys
from graph import ROOT,records
sys.path.insert(0,str(ROOT))
import mixed
count=0
for b,m,A,L,e,G,R in records('mixed'):
    for h in (1+e,3+e,5+e):
        got=mixed.get(A*h,b,m)
        if got[:5]!=[b,m,A,L,e]:
            print('input',A*h,b,m,'intended A,e',A,e,'used A,e',got[2],got[4])
            count+=1
print('overlap',count)
assert count==12
