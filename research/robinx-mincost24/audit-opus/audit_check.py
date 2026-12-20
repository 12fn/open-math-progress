# Independent scorer/feasibility checker for RobinX MinCost24 (opus audit). Uses only stdlib.
import xml.etree.ElementTree as ET, sys, collections, itertools, math
INST='../sources/MinCost24.xml'
root=ET.parse(INST).getroot()
teams=[int(t.get('id')) for t in root.iter('team')]
slots=[int(s.get('id')) for s in root.iter('slot')]
print('teams',len(teams),sorted(teams)==list(range(24)),'slots',len(slots),min(slots),max(slots))
fmt=root.find('Structure/Format'); print('format', {c.tag:c.text for c in fmt}, 'addgames children',len(list(root.find('Structure/AdditionalGames'))))
cons=root.find('Constraints'); print('constraint groups', [(c.tag,len(list(c))) for c in cons])
print('objective', root.find('ObjectiveFunction/Objective').text)
print('other data', [(c.tag,len(list(c))) for c in root.find('Data')])
cost={}; dup=0
for c in root.iter('cost'):
    k=(int(c.get('team1')),int(c.get('team2')),int(c.get('slot')))
    if k in cost: dup+=1
    cost[k]=int(c.get('cost'))
print('cost entries',len(cost),'dups',dup,'slots priced',sorted({k[2] for k in cost})[0],sorted({k[2] for k in cost})[-1],len({k[2] for k in cost}))
print('min/max cost',min(cost.values()),max(cost.values()),'negatives',sum(v<0 for v in cost.values()))
full=all((h,a,r) in cost for h in range(24) for a in range(24) for r in range(23)); print('full 24x24x23 table', full)
def load(path):
    r=ET.parse(path).getroot()
    g=[(int(m.get('home')),int(m.get('away')),int(m.get('slot'))) for m in r.iter('ScheduledMatch')]
    ov=r.find('MetaData/ObjectiveValue'); return g, (ov.get('objective') if ov is not None else None)
def check(path):
    g,claim=load(path); ok=True
    if len(g)!=276: print('  count',len(g)); ok=False
    pairs=collections.Counter(frozenset((h,a)) for h,a,r in g)
    if any(h==a for h,a,r in g): print('  self game'); ok=False
    if len(pairs)!=276 or max(pairs.values())!=1: print('  pair problem'); ok=False
    tr=collections.Counter()
    for h,a,r in g: tr[(h,r)]+=1; tr[(a,r)]+=1
    if set(tr)!={(t,r) for t in range(24) for r in range(23)} or max(tr.values())!=1: print('  team-round problem', len(tr)); ok=False
    if any(not 0<=r<23 for _,_,r in g): print('  slot out of compact range'); ok=False
    tot=sum(cost[x] for x in g)
    byr=[sum(cost[x] for x in g if x[2]==r) for r in range(23)]
    # cheaper orientation lower check
    flip=sum(min(cost[(h,a,r)],cost[(a,h,r)]) for h,a,r in g)
    print(path,'feasible',ok,'total',tot,'claimed',claim,'min-orientation total',flip)
    print('  by round',byr)
    return g
A=check('../certificates/MinCost24.xml'); B=check('../sources/incumbent.xml')
for p in ['../certificates/first.xml']: check(p)
