import json,ast,collections
from own_moves import workbook
D={}
for d in workbook('../../data.zip'):
    k=d.get('name','')
    try:n=int(d['crossing_number'])
    except: continue
    if n>13: continue
    D[k]={q:d.get(q,'') for q in ('crossing_number','alternating','almost_alternating','turaev_genus','pd_notation','khovanov_unreduced_integral_vector','jones_polynomial_vector','kauffman_polynomial','kauffman_polynomial_vector','homfly_polynomial_vector','mutant','arc_index','braid_index','torus_knot')}
print(len(D),{k for d in [d] for k in d if 'auff' in k or 'ltern' in k or 'uraev' in k or 'dealt' in k})
json.dump(D,open('own_rows.json','w'))
c=collections.Counter((int(v['crossing_number']),v['alternating'],repr(v['almost_alternating']),v['turaev_genus']) for v in D.values())
for x in sorted(c):print(x,c[x])
