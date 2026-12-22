"""Tabulate the checked results. Run report.py first."""
import collections,csv,json
from verify import require
R=list(csv.DictReader(open('results.tsv'),delimiter='\t'))
J=json.load(open('jones.json'))
D=json.load(open('rows.json'))
require(len(R)==len(D)==6236 and list(D)==[r['name'] for r in R],'order')
for n in range(8,14):
 match=[r for r in R if len(D[r['name']][2])==n and len(J[r['name']][1])==n]
 print(n,'span n-1',len(match),'of which AA',sum(r['AA']=='yes' for r in match))
 for y in ('yes','no','?'):
    z=[r for r in R if len(D[r['name']][2])==n and r['AA']==y]
    if not z:continue
    print(n,y,len(z),'reasons',dict(collections.Counter(r['lower_bound_reason'] for r in z)),
          'extra crossings',dict(sorted(collections.Counter(int(r['crossings'])-n for r in z).items())))
    if y=='no':
        require(all(len(J[r['name']][1])<=n-1 for r in z),'Jones span')
        print('negative indices',', '.join(r['name'].split('_')[1] for r in z))
    print('max moves',max(int(r['moves']) for r in z))
print('Twelve already flagged Y',[r['name'] for r in R if r['name'].startswith('12n_') and r['KI_AA']=='Y'])
print('Jablan',dict(collections.Counter((r['AA'],r['lower_bound_reason']) for r in R if r['name'].startswith('12n_') and r['KI_gT']!='1')))
print('Lower bounds',dict(collections.Counter(r['lower_bound_reason'] for r in R)))
K=json.load(open('allcells.json'))
print('Khovanov candidates',len(K),'sides',sum(map(len,K.values())),'multiple cells',sum(isinstance(a,list) for r in K.values() for a in r.values()))
print('v distribution',dict(sorted(collections.Counter(int(l.split()[0]) for l in open('forced')).items())))
