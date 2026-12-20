import sys
from collections import defaultdict
from fractions import Fraction
path=sys.argv[1]
weights=sys.argv[2]
unit=10**8
w={}
for line in open(weights):
 a,b,c=line.split()
 a,b=int(a),int(b)
 w[a,b]=round(Fraction(c)*unit/(2 if not b or a==b else 4)/4)
print(len(w))
for (a,b),v in w.items():print(a,b,v)
total=sum((2 if not b or a==b else 4)*4*v for (a,b),v in w.items())
goal=defaultdict(int)
for i in range(169):
 goal[169,i]+=total//2
 for j in range(i):
  d=tuple(sorted((abs(i//13-j//13),abs(i%13-j%13)),reverse=True))
  v=w.get(d,0)
  goal[169,i]-=v
  goal[169,j]-=v
  if v:goal[i,j]=-v
st=defaultdict(lambda:defaultdict(float))
for l in open(path):
 a,b,h,c,d,*row=l.split()
 for rev in range(2):
  for flip in range(2):
   for tr in range(2):
    def perm(i):
     if i==169:return i
     x,y=divmod(i,13)
     if rev:x=12-x
     if flip:y=12-y
     if tr:x,y=y,x
     return 13*x+y
    s=tr,10-int(b) if flip else int(b)
    for i in range(0,len(row),3):
     u,v,q=row[i:i+3]
     key=tuple(sorted((perm(int(u)),perm(int(v))),reverse=True))
     st[s][key]+=float(q)*unit/8
co={}
for key in set().union(*st.values()):
 slots=[k for k in st if key in st[k]]
 extra=(goal[key]-sum(st[k][key] for k in slots))/len(slots)
 assert abs(extra)<100
 x=y=0
 for k in slots:
  x+=st[k][key]+extra
  co[k,key]=round(x)-y
  y=round(x)
 assert y==goal[key]
for k in sorted(st):
 print(*k,len(st[k]))
 for key in sorted(st[k]):print(*key,co[k,key])
