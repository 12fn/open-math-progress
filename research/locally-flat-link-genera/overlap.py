"""Check attribution using the two pinned prior tables. Do not equate orientation suffixes across systems."""
from check import *
import gzip
def analyze():
    rows=collections.defaultdict(list)
    src=Path('sources/genus_table.csv.gz')
    assert hashlib.sha256(src.read_bytes()).hexdigest()=='4837549a2962be2f9f3d24c02a2dfcab6bddd5ad29b904b21fed5615bd0e44af'
    with gzip.open(src,'rt') as f:
        for d in csv.DictReader(f):
            if int(d['crossings'])<=11:rows[d['link']].append(d)
    src=Path('sources/linkinfo_upper.csv')
    assert hashlib.sha256(src.read_bytes()).hexdigest()=='020a7560a15cd9824fb819150540789a0ae22e1282d3d5f0618e32147e634d52'
    upper={d['name']:d for d in csv.DictReader(src.open())}
    cnt=collections.Counter()
    C=json.load(open('certificates.json'))
    for d in workbook():
        n=d['name'];base=n.split('{')[0];a=rows[base]
        assert len(a)==2**(int(d['components'])-1)
        c=C[n];k=c['lower'][0];x=upper.get(n,{})
        if k=='arf':
            cnt['Arf on same base',max(int(b['g_arf']) for b in a)]+=1
        if d['smooth_four_genus']=='[0,1]':
            cnt['prior oriented upper',x.get('our_upper','?')]+=1
            if x.get('our_lower')=='1':print('prior smooth lower one',n,x['our_upper'])
        if n in annulus9 or n in minor4 or base in ['L11a192','L11n118']:
            print(n,x.get('our_lower'),x.get('our_upper'))
    for base in ['L6a5','L9a44']:
        print(base,[(d['oriented'],d['g_arf'],d['lower'],d['upper']) for d in rows[base]])
    print(cnt)
if __name__=='__main__':analyze()
