"""Regenerate the whole results table from checked witnesses. No search modules."""
import csv,json,hashlib,collections,sys,io
import bounds,verify,graphverify
from verify import require
def generate():
    data=json.load(open('rows.json'))
    require(hashlib.sha256(open('rows.json','rb').read()).hexdigest()=='4858ec95362ac816f600e86c189db4e4d17f71bc74453e735616c136be4bf580','unexpected extract')
    for n,limit in ((11,185),(12,888),(13,5110)):
        require({k for k,(_,_,p) in data.items() if len(p)==n}=={f'{n}n_{i}' for i in range(1,limit+1)},'missing index')
    verify.main()
    low=bounds.audit(data)
    allcells=json.load(open('allcells.json'))
    needs={row['knot'] for row in csv.DictReader(open('checked.tsv'),delimiter='\t')
           if ',' in row['switch0'] and row['knot'] not in low}
    require(needs==set(allcells),'missing graph cases')
    for k in graphverify.audit(data):low[k]='graph'
    print(collections.Counter(low.values()))
    f=io.StringIO()
    out=csv.writer(f,delimiter='\t',lineterminator='\n')
    out.writerow(['name','KI_AA','KI_gT','AA','gT','dalt','lower_bound_reason','moves','crossings','switch0','s0','s1'])
    stats=collections.Counter()
    for k,row in zip(data,csv.DictReader(open('checked.tsv'),delimiter='\t'),strict=True):
        require(k==row['knot'],'coverage/order')
        a,g,p=data[k]
        n=len(p)
        require(verify.count(p,0)+verify.count(p,1)<=n,'input diagram genus')
        d=1+row['switch0'].count(',')
        t=1+(k in low)
        require(t<=d and int(row['state0'])+int(row['state1'])==int(row['crossings'])+2-2*d,'inconsistent bounds')
        val=str(d) if t==d else '[1,2]'
        aa=('yes' if d==1 else 'no' if t==2 else '?')
        require(a!='Y' or aa=='yes','previous positive')
        require(g not in ('1','2') or g==val,'previous genus')
        out.writerow([k,a,g,aa,val,val,low.get(k,'nonalternating'),len(row['moves'].split(',')) if row['moves'] else 0,row['crossings'],row['switch0'],row['state0'],row['state1']])
        stats[n,a,g,aa]+=1
    for x in sorted(stats):print(x,stats[x])
    table=list(csv.DictReader(io.StringIO(f.getvalue()),delimiter='\t'))
    require(len(data)==len(table)==6236,'coverage')
    jablan={int(i) for i in open('jablan35.txt').read().split()}
    require(len(jablan)==35 and jablan=={int(r['name'][4:]) for r in table if r['name'].startswith('12n_') and r['KI_gT']!='1'},'Jablan exceptions')
    for r in table:
        if r['AA']=='?':print('unsettled',r['name'])
    print('Totals',collections.Counter(r['AA'] for r in table))
    print('Jablan positives',[r['name'] for r in table if r['name'].startswith('12n_') and int(r['name'][4:]) in jablan and r['AA']=='yes'])
    return f.getvalue()
def compare(actual,expected):
    require(actual==expected,'incorrect results table')
if __name__=='__main__':
    s=generate()
    if sys.argv[1:]==['--write']:open('results.tsv','w').write(s)
    else:compare(open('results.tsv').read(),s)
