"""Apply the new theorem to the earlier KnotInfo table, checking each changed PD."""
import csv, json, sys
import topology as top
from witness import volume,system
from bounds import U, V, add, times, neg, require
from itertools import combinations
from collections import Counter

def verify_pd(pd):
    ends = {}
    for i,c in enumerate(pd):
        require(len(c)==4,'crossing')
        for j,a in enumerate(c):
            ends.setdefault(a,[]).append((i,j))
    swap = {}
    for x,y in ends.values():
        swap[x],swap[y] = y,x
    def cycles(turn):
        left = set(swap)
        total = 0
        while left:
            h = min(left)
            total += 1
            while h in left:
                left.remove(h)
                i,j = swap[h]
                h = (i,(j+turn)%4)
        return total
    require(cycles(2)==2 and cycles(1)==len(pd)+2,'planar knot')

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
        require(value(row[prefix+'_lo'])<b[0]<=b[1]<value(row[prefix+'_hi']),('interval',c['name'],prefix,b))
    require(78*U//1000<gap[0] and gap[1]<88166988190*10**12,'deficit')
    require(n==int(row['lower'])<m and row['exact']=='open','old')
    return n+1,m

def value(s):
    a,b = s.split('.')
    require(len(b)==12,'units')
    return int(a+b)*10**12

def check(emit):
    with open('previous.tsv') as f:
        prev = list(csv.DictReader(f,delimiter='\t'))
    require(len(prev)==len(set(r['knot'] for r in prev))==2772,'base count')
    require(sum(r['exact']=='yes' for r in prev)==386,'base exact')
    changed = []
    for row in prev:
        a,b = value(row['gap_lo']),value(row['gap_hi'])
        require(b-a==10**12 and a>0,'old gap')
        if b<=78*U//1000 or a>=88167*U//10**6: continue
        changed.append(row)
    with open('changes.json') as f: cert = json.load(f)
    require(len(cert)==len(changed)==32,'changed count')
    counts = Counter()
    out = 'knot\tgap_lo\tgap_hi\told_lower\tnew_lower\tupper\texact\n'
    for c,row in zip(cert,changed):
        lb,ub = verify(c,row)
        counts[ub-lb] += 1
        out += '\t'.join([row[k] for k in ('knot','gap_lo','gap_hi','lower')]+
                         [str(lb),str(ub),'yes' if lb==ub else 'open'])+'\n'
    require(counts=={0:21,1:11},'changes')
    print('updated',counts)
    if emit:
        with open('changes.tsv','w') as f: f.write(out)
    with open('changes.tsv') as f: require(out==f.read(),'table')

if __name__=='__main__': check(sys.argv[1:]==['--emit'])
