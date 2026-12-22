import csv,snappy,warnings; warnings.filterwarnings('ignore')
from collections import Counter
R=list(csv.DictReader(open('../knots.tsv'),delimiter='\t'))
print('open rows by (lower,upper):',sorted(Counter((int(r['lower']),int(r['upper'])) for r in R if r['exact']=='open').items())[:12])
hits=[]
for r in R:
    if int(r['lower'])<=10:
        i=[x.name() for x in snappy.Manifold(r['isosig']).identify()]
        c=[x for x in i if x.startswith(('m','s','v','t','o9','o10'))]
        if c: hits.append((r['knot'],c,r['lower'],r['upper']))
print('rows with lower<=10 found in SnapPy census through 10:',hits, 'of',sum(int(r['lower'])<=10 for r in R))
print('lower<=10, by upper',Counter(int(r['upper']) for r in R if int(r['lower'])<=10))
vs=sorted((float(M.volume()),M.name()) for M in snappy.OrientableCuspedCensus if M.num_cusps()==1 and M.homology().betti_number()==1 and str(M.homology())=='Z')
import bisect
W=[v for v,_ in vs]; near=[]
for r in R:
    if int(r['lower'])<=10:
        v=float(r['V_lo']); i=bisect.bisect(W,v-1e-7)
        while i<len(W) and W[i]<v+1e-7: near.append((r['knot'],vs[i][1])); i+=1
print('census H1=Z one-cusped',len(vs),'same-volume candidates',near)
