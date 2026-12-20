# Independent scorer/feasibility checker (audit-opus). Uses xml.etree only.
import sys, itertools, xml.etree.ElementTree as ET
import os; D=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..') + '/'
inst=ET.parse(D+'data/MinCost26.xml').getroot()
teams=[int(t.get('id')) for t in inst.iter('team')]
slots=[int(s.get('id')) for s in inst.find('Resources').find('Slots')]
n=len(teams)
cons=inst.find('Constraints')
nonempty=[c.tag for c in cons if len(c)>0]
print('teams',n,'slots declared',len(slots),'nonempty constraint groups',nonempty)
print('format', [(e.tag,e.text) for e in inst.find('Structure').find('Format')])
print('additional games', len(inst.find('Structure').find('AdditionalGames')))
C={}
dup=0
for c in inst.iter('cost'):
    k=(int(c.get('team1')),int(c.get('team2')),int(c.get('slot')))
    if k in C: dup+=1
    C[k]=int(c.get('cost'))
print('cost entries',len(C),'dups',dup,'slots priced',sorted({k[2] for k in C})[:1],max(k[2] for k in C))
print('min/max cost', min(C.values()), max(C.values()))
asym=sum(1 for (i,j,s),v in C.items() if i!=j and C.get((j,i,s))!=v)
print('asymmetric directed entries', asym)
zeros_off=sum(1 for (i,j,s),v in C.items() if i!=j and v==0)
print('off-diagonal zero costs', zeros_off)
def check(path):
    sol=ET.parse(path).getroot()
    G=[(int(m.get('home')),int(m.get('away')),int(m.get('slot'))) for m in sol.iter('ScheduledMatch')]
    ok=True; errs=[]
    pairs={}
    appear={}
    for h,a,s in G:
        if h==a: errs.append(('self',h,s))
        if h not in teams or a not in teams: errs.append(('team',h,a))
        if s not in slots: errs.append(('slot',s))
        p=frozenset((h,a)); pairs[p]=pairs.get(p,0)+1
        for t in (h,a): appear[(t,s)]=appear.get((t,s),0)+1
    used=sorted({s for _,_,s in G})
    for p in itertools.combinations(teams,2):
        if pairs.get(frozenset(p),0)!=1: errs.append(('pair',p,pairs.get(frozenset(p),0)))
    for k,v in appear.items():
        if v>1: errs.append(('twice',k,v))
    # compact: every team plays in each used slot, number used slots = n-1
    for s in used:
        for t in teams:
            if appear.get((t,s),0)!=1: errs.append(('compact',t,s))
    unpriced=[g for g in G if g not in C]
    cost=sum(C.get(g,0) for g in G)
    rs=[sum(C[g] for g in G if g[2]==s) for s in used]
    return len(G),used,errs[:10],len(errs),unpriced[:5],cost,rs
for f in ['cert/schedule.xml','data/MinCost26_SolALNS.xml']:
    r=check(D+f)
    print(f,'games',r[0],'slots used',len(r[1]),r[1][0],r[1][-1],'nerr',r[3],r[2],'unpriced',r[4],'COST',r[5])
    print('  round sums',r[6])
# orientation test and zero-cost distribution
from collections import Counter
for f in ['cert/schedule.xml','data/MinCost26_SolALNS.xml']:
    sol=ET.parse(D+f).getroot()
    G=[(int(m.get('home')),int(m.get('away')),int(m.get('slot'))) for m in sol.iter('ScheduledMatch')]
    print(f,'reversed-orientation cost',sum(C[(a,h,s)] for h,a,s in G),'min-orientation',sum(min(C[(a,h,s)],C[(h,a,s)]) for h,a,s in G), 'zero-cost games used',sum(1 for g in G if C[g]==0))
z=Counter((k[2]) for k,v in C.items() if v==0 and k[0]!=k[1]); print('offdiag zeros by slot',sorted(z.items()))
zt=Counter((k[0]) for k,v in C.items() if v==0 and k[0]!=k[1]); print('by team1',sorted(zt.items()))
