from t3 import *
gaps=[n for n in CS if CS[n]['separation']]
st=collections.Counter();miss=[]
for n in gaps:
    r=R[n];k=int(r['components']);s=r.get('rasmussen_s_invariant')
    G=int(CS[n]['smooth'])
    try:s=int(s)
    except:miss.append((n,s));continue
    st[(abs(s)+1-k+1)//2==G, (abs(s)+1-k)//2]+=1
    if (abs(s)+1-k)/2<G:miss.append((n,s,k,G))
print(st,miss)
for n in ['L11n139{0}','L11n139{1}','L10n14{1}','L10n14{0}','L11n39{0}','L11n39{1}','L11n112{0}','L11n112{1}','L11n113{1}','L11n113{0}','L11n15{0}','L11n30{0}']:
    r=R[n];print(n,r['multivariable_alexander'],r['topological_four_genus'],r['smooth_four_genus'],'s',r.get('rasmussen_s_invariant'),r.get('weak_splitting_number'))
# count prior-only: of 251 newly smooth: and of s-inv bound mismatch
sm=[n for n in CS if CS[n]['prior_smooth'].startswith('[') and CS[n]['smooth'] in '01']
print('smooth new',len(sm),collections.Counter((CS[n]['smooth'],CS[n]['lower']) for n in sm))
pr=collections.Counter()
for n in CS:
    r=CS[n];lo=int(r['prior_top'][1]);
    pr[('top',r['top'],'prior_s',r['prior_smooth'],'prior_t',r['prior_top'])]+=0
    # forced: prior_smooth == lower end
    if r['prior_smooth']==str(lo):pr['forced']+=1
pr=+pr;print(pr)
print('counts',len(CS),sum(CS[n]['top'].isdigit() for n in CS),sum(CS[n]['smooth'].isdigit() for n in CS),len(gaps),sum(CS[n]['gZ_and_galg'].isdigit() for n in CS))
print('smooth agreeing with exact prior',sum(CS[n]['prior_smooth'].isdigit() and CS[n]['prior_smooth']==CS[n]['smooth'] for n in CS),'conflict',[n for n in CS if CS[n]['prior_smooth'].isdigit() and CS[n]['prior_smooth']!=CS[n]['smooth']])
# would crude signature (without nullity) / LinkInfo s already... which sig rows are given by |s| alone
print(collections.Counter((CS[n]['lower'],int(R[n]['nullity'])>0) for n in CS))
# all interval rows equal all interval rows
iv={n for n,r in R.items() if r['topological_four_genus'].startswith('[')};print(iv==set(CS),len(R))
# across whole table s-invariant vs smooth
v=[(n,R[n]['rasmussen_s_invariant'],R[n]['smooth_four_genus']) for n in R if R[n]['smooth_four_genus'].isdigit() and str(R[n].get('rasmussen_s_invariant','')).lstrip('-').isdigit() and (abs(int(R[n]['rasmussen_s_invariant']))+1-int(R[n]['components']))/2>int(R[n]['smooth_four_genus'])]
print('LinkInfo s violating smooth',v)
