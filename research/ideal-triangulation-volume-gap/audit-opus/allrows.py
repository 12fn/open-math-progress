import csv,json,re,warnings; warnings.filterwarnings('ignore')
from pathlib import Path
import database_knotinfo,snappy
csv.field_size_limit(10**9)
pd={r['name']:json.loads(r['pd_notation']) for r in csv.DictReader(open(Path(database_knotinfo.__file__).parent/'csv_data/knotinfo_data_complete.csv',encoding='utf8'),delimiter='|') if r['tetrahedral_census_name'].startswith('[[10')}
bad=[];n=0
for r in csv.DictReader(open('../knots.tsv'),delimiter='\t'):
    M=snappy.Manifold(r['isosig']); X=snappy.Link([tuple(x) for x in pd[r['knot']]]).exterior(); ok=False
    for _ in range(60):
        try:
            if M.is_isometric_to(X): ok=True;break
        except RuntimeError: pass
        X.randomize(); 
        if _>5: M.randomize()
    n+=1
    if not ok or snappy.Manifold(r['isosig']).num_tetrahedra()!=int(r['upper']): bad.append(r['knot'])
print(n,'bad',bad)
