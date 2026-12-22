"""Check every certificate again and compare the results with the CSV files.

python tables.py                 all three tables
python tables.py ranges          one table (ranges, known or alternating)
python tables.py ranges --write  write the CSV file again
"""
from check import need, ROOT, check, read
from check_upper import ALL, verify, witness
from database_knotinfo import link_list
from fractions import Fraction
from collections import Counter
import csv,json,sys
import alternating

def table(mode,write=False):
    db=link_list()[1:]
    nonhyp={'3_1','5_1','7_1','8_19','9_1','10_124','11a_367'}
    need({r['name'] for r in db if r['crosscap_number'] and r['volume']=='0'}==nonhyp,'scope')
    need(len(db)==len(set(r['name'] for r in db))==12966,'KnotInfo scope')
    need(all(not r['crosscap_number'] for r in db if r['name'].startswith('13')),'changed 13-crossing data')
    if mode=='alternating':
        alt=alternating.values()
        need(len(alt)==4878 and alt['13a_4878']==1,'13a scope')
    results=[];stats=Counter();sharp=[];closed=set()
    for r in db:
        k=r['name'];cc=r['crosscap_number']
        if mode=='ranges':
            if not cc.startswith('['):continue
            a,b=json.loads(cc)
        elif mode=='known':
            if not cc.isdigit() or k in nonhyp:continue
            a=b=int(cc)
        else:
            if k not in alt or k=='13a_4878':continue
            a=b=alt[k]
        p=json.loads(r['pd_notation'])
        try:lo,hi=check(p,read(k))
        except Exception:
            print('Certificate failed',k,flush=True)
            raise
        lb=lo//6000000+2
        need(hi<=(lb-1)*6000000,'straddles threshold '+k)
        cap=min(b,2*int(r['three_genus']))
        if lb>cap:raise ValueError('CONTRADICTION '+k)
        if mode!='alternating':
            estimate=2*Fraction(r['maximum_cusp_volume'])/Fraction(r['meridian_length'])
            need(lo<estimate*10**6<hi,'published numerical data '+k)
        if a!=b and lb==b:
            closed.add(k)
            verify(k,p,witness(k))
        rec=dict(knot=k,lower=a,upper=b,genus=int(r['three_genus']),
                 H_lower_micro=lo,Hmax_upper_micro=hi,cusp_bound=lb,
                 improves=int(lb>a),new_exact=int(a!=b and lb==b),
                 sharp=int(lb==b))
        results.append(rec)
        stats[a,b,lb]+=1
        sharp.append((Fraction(lo,cap-1),Fraction(hi,cap-1),k))
    if mode=='ranges':
        need(closed==set(ALL),'closures')
        need([r['knot'] for r in results if not r['improves']]==['12n_556'],'unchanged')
    need(len(results)==dict(ranges=573,known=2397,alternating=4877)[mode],'coverage')
    path=ROOT/(mode+'.csv')
    if write:
        with path.open('w') as f:
            w=csv.DictWriter(f,fieldnames=results[0],lineterminator='\n')
            w.writeheader();w.writerows(results)
    with path.open() as f:
        need(list(csv.DictReader(f))==[{k:str(x) for k,x in r.items()} for r in results],'CSV mismatch')
    print(mode,len(results),'improve',sum(r['improves'] for r in results),
          'new exact',len(closed),'sharp',sum(r['sharp'] for r in results),'contradictions 0')
    print(sorted(stats.items()))
    sharp.sort(reverse=True)
    print('largest lower ratios H/(cap-1)',[(k,float(x/10**6),float(y/10**6)) for x,y,k in sharp[:4]])
if __name__=='__main__':
    for mode in ['ranges','known','alternating']:
        if mode in sys.argv or not {'ranges','known','alternating'}&set(sys.argv):
            table(mode,'--write' in sys.argv)
