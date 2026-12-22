import json,csv,subprocess,random
from concurrent.futures import ThreadPoolExecutor
from database_knotinfo import link_list
R=[r for r in link_list()[1:] if r['pd_notation'] and r['name']!='0_1']
def run(rows):
    t='\n'.join(str(len(json.loads(r['pd_notation'])))+' '+' '.join(str(x) for c in json.loads(r['pd_notation']) for x in c) for r in rows)
    return [tuple(map(int,l.split())) for l in subprocess.check_output(['./st'],input=t,text=True).splitlines()]
def par(rows):
    ch=[rows[i::6] for i in range(6)]
    with ThreadPoolExecutor(6) as e: o=list(e.map(run,ch))
    return {r['name']:v for c,x in zip(ch,o) for r,v in zip(c,x)}
alt=[r for r in R if r['alternating']=='Y']
res=par(alt);D={r['name']:r for r in alt}
small=[k for k in res if not k.startswith('13')]
print('alternating <=12:',len(small),'state min != KnotInfo:',[(k,res[k],D[k]['crosscap_number']) for k in small if str(res[k][0])!=D[k]['crosscap_number']][:20])
print('Seifert state rank != 2g:',[(k,res[k],D[k]['three_genus']) for k in res if res[k][1]!=2*int(D[k]['three_genus'])][:10])
A={r['knot']:r for r in csv.DictReader(open('../../alternating.csv'))}
t=[k for k in res if k.startswith('13')]
print('13a:',len(t),'differs from author:',[(k,res[k]) for k in t if k!='13a_4878' and int(A[k]['upper'])!=res[k][0]][:10],'absent:',[k for k in t if k not in A])
print('13a_4878:',res['13a_4878'],D['13a_4878']['dt_notation'],D['13a_4878'].get('braid_notation'),D['13a_4878']['three_genus'],D['13a_4878'].get('torus') )
print('11a_367, 9_1',res['11a_367'],res['9_1'])
S='11n_179 12n_669 '+' '.join('12n_'+x for x in '113 140 201 206 227 266 364 365 671 682 698 766 771 781 788 819 847 865 882 883'.split())
print({k:v for k,v in par([r for r in R if r['name'] in S.split()]).items()})
