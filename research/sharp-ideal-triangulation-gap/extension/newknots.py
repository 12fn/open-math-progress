"""Check the two knots settled by Theorem A of ../extension.md, 10_32 and 12n_783.

    python3 -B newknots.py

Needs only Python 3.12 and this folder with the one above it. Nothing is written.
"""
import csv, json, sys
from itertools import combinations
from pathlib import Path
HERE = Path(__file__).resolve().parent
MAIN = HERE.parent
sys.path.insert(0,str(MAIN))
import topology as top
from bounds import U, V, add, neg, require, times
from knots import value, verify_pd
from witness import system, volume

# The bounds of the open interval in which Theorem A excludes every value of d.
LOW = 88166988191*10**12              # above d_*
HIGH = 89224521929*10**12             # below d_2

def read(path):
    with open(path) as f:
        return list(csv.DictReader(f,delimiter='\t'))

def verify(c,row):
    verify_pd(c['pd'])
    require(c['name']==row['knot'] and c['signature']==row['isosig'],'row')
    T = top.replay(c)
    m = top.count(T)
    require(m==int(row['upper']),'size')
    orbits = []
    for i in range(m):
        for ab in combinations(top.V,2):
            e = top.orbit(T,i,ab)
            if min(e)==(i,ab): orbits.append(e)
    require(len(orbits)==m,'edges')
    vol = volume(system(m,orbits),c['angles'])
    n = int(row['Thurston'])
    gap = add(times(n,V),neg(vol))
    for prefix,b in [('V',vol),('gap',gap)]:
        require(value(row[prefix+'_lo'])<b[0]<=b[1]<value(row[prefix+'_hi']),'interval')
    require((n-1)*V[1]<vol[0] and LOW<gap[0]<=gap[1]<HIGH,'gap')
    require(n==int(row['lower'])<m and row['exact']=='open','old')
    return n+1,m

prev = read(MAIN/'previous.tsv')
near = [r for r in prev if value(r['gap_hi'])>LOW and value(r['gap_lo'])<HIGH]
with open(HERE/'knots.json') as f: cert = json.load(f)
require([r['knot'] for r in near]==[c['name'] for c in cert]==['10_32','12n_783'],'rows')
out = 'knot\tgap_lo\tgap_hi\told_lower\tnew_lower\tupper\texact\n'
for c,row in zip(cert,near):
    lower,upper = verify(c,row)
    require(lower==upper,'exact')
    out += '\t'.join([row[k] for k in ('knot','gap_lo','gap_hi','lower')]+[str(lower),str(upper),'yes'])+'\n'
    print(row['knot'],'complexity',lower)
with open(HERE/'knots.tsv') as f: require(out==f.read(),'table')
groups = [{r['knot'] for r in rows if r['exact']=='yes'} for rows in (prev,read(MAIN/'changes.tsv'),read(HERE/'knots.tsv'))]
total = set().union(*groups)
require([len(g) for g in groups]==[386,21,2] and len(total)==409 and len(prev)==2772,'count')
print('exact rows',' + '.join(str(len(g)) for g in groups),'=',len(total),'of',len(prev))
