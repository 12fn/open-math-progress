# Independent check of lower.dual (opus audit)
import xml.etree.ElementTree as ET, itertools, collections
root=ET.parse('../sources/MinCost24.xml').getroot()
cost={(int(c.get('team1')),int(c.get('team2')),int(c.get('slot'))):int(c.get('cost')) for c in root.iter('cost')}
L=open('../certificates/lower.dual').read().split('\n')
D,ns=map(int,L[0].split()); u=[int(x) for x in L[1:829]]
sets=[]
for line in L[829:]:
    if not line.strip(): continue
    t=list(map(int,line.split())); sets.append((t[0],t[1:]))
print('D',D,'nsets',ns,len(sets))
pid={}
for k,(i,j) in enumerate(itertools.combinations(range(24),2)): pid[(i,j)]=k
assert len(pid)==276
bad=0
for w,S in sets:
    if w>0 or len(S)%2==0 or len(set(S))!=len(S) or not all(0<=x<828 for x in S): bad+=1
print('bad sets',bad)
member=collections.defaultdict(set)
for k,(w,S) in enumerate(sets):
    for x in S: member[x].add(k)
viol=0; minslack=None
for h in range(24):
  for a in range(24):
    if h==a: continue
    for r in range(23):
      rows=[pid[(min(h,a),max(h,a))],276+24*r+h,276+24*r+a]
      cnt=collections.Counter()
      for x in rows:
        for k in member[x]: cnt[k]+=1
      lhs=sum(u[x] for x in rows)+sum(sets[k][0] for k,c in cnt.items() if c>=2)
      s=D*cost[(h,a,r)]-lhs
      if s<0: viol+=1
      minslack=s if minslack is None else min(minslack,s)
rhs=sum(u)+sum(w*(len(S)//2) for w,S in sets)
print('violations',viol,'min slack',minslack,'rhs',rhs,'bound',-(-rhs//D))
