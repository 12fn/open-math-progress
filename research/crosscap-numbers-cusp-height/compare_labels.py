"""Compare our 13-crossing alternating values with Thomas Kindred's published list.

Run download_comparison_data.py first. The two lists number the knots
differently, so they are matched by DT code, not by serial number.
"""
import ast,csv
from alternating import ROOT,values
from check import need
from database_knotinfo import link_list
def key(dt):
    m={};n=26
    for i,x in enumerate(dt):
        a=2*i;b=abs(x)-1;m[a]=b;m[b]=a
    return min(tuple((s*(m[(u+s*i)%n]-u))%n+1 for i in range(0,n,2))
               for u in range(n) for s in [1,-1])
def load(name):
    with (ROOT/'downloaded'/name).open() as f:return list(csv.reader(f))[1:]
if __name__=='__main__':
    dt=load('DTcodes_13.csv')
    labels={key(ast.literal_eval(d)):s for d,s in dt}
    theirs={s:int(v) for s,v in load('CrosscapNumbers_0_13.csv') if s.startswith('13_')}
    need(len(labels)==len(dt) and set(labels.values())==set(theirs),'DT list')
    ours=values()
    pairs={r['name']:labels[k] for r in link_list()[1:] if r['name'].startswith('13a_')
           for k in [key(ast.literal_eval(r['dt_notation'])[0])] if k in labels}
    need(len(pairs)==len(set(pairs.values()))==4678,'matching')
    need(set(pairs.values())=={'13_'+str(i) for i in range(4878) if not 4201<=i<=4400},'missing block')
    differ=[(k,s,ours[k],theirs[s]) for k,s in pairs.items() if ours[k]!=theirs[s]]
    need(differ==[('13a_4878','13_0',1,2)],'differences')
    print('4678 knots matched,',4878-len(pairs),'not in the DT file, 4677 values agree')
    print('13a_4878 (their 13_0): 1 here, 2 in this older file; corrected by Bahena, Kindred and Parsley')
