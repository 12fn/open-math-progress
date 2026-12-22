"""Can the mutant K' in proof.md Section 4 be an alternating knot? Mutation preserves Jones, HOMFLY and (Ruberman) volume."""
import json,ast,regina as R,snappy,collections
D=json.load(open('own_rows.json'));N={l.split('\t')[0]:l.rstrip('\n').split('\t') for l in open('../../results.tsv')}
neg=[k for k in N if N[k][3]=='no'];print(collections.Counter(N[k][6] for k in neg))
lk=lambda k:R.Link.fromPD(json.loads(D[k]['pd_notation']))
def J(L):
    a=str(L.jones());M=R.Link(L);M.reflect();return min(a,str(M.jones()))
def H(L):
    a=str(L.homflyAZ());M=R.Link(L);M.reflect();return min(a,str(M.homflyAZ()))
T={k:J(lk(k)) for k in neg};S=set(T.values())
A=collections.defaultdict(list)
for k,v in D.items():
    if v['alternating']=='Y' and int(v['crossing_number'])>2:
        j=J(lk(k))
        if j in S:A[j].append(k)
vol=lambda k:float(snappy.Manifold('PD:'+v2(k)).volume()) if 0 else float(snappy.Link(json.loads(D[k]['pd_notation'])).exterior().volume())
nh=[];hit=0
for k in sorted(neg):
    M=snappy.Link(json.loads(D[k]['pd_notation'])).exterior()
    if not M.solution_type().startswith('all tetrahedra pos'):nh.append((k,M.solution_type()))
    span=lk(k).jones();span=(span.maxExp()-span.minExp())//2
    for a in A.get(T[k],[]):
        h=H(lk(a))==H(lk(k));d=abs(vol(a)-float(M.volume()));hit+=1
        print(k,N[k][6],a,'span',span,'HOMFLY equal',h,'volume gap %.4f'%d)
print('Jones coincidences',hit,'non-geometric',nh)
