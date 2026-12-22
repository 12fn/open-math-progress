"""Record hashes of the completed computation. Only for creating the release."""
from graphverify import sha
import json
paths=['forced','planes.json']
for v in range(3,12):
    path='b'+str(v)
    log='log'+str(v)
    sub='supports'+str(v)
    n=sum(1 for _ in open(sub))
    assert any(l.startswith('end '+str(n)+' ') for l in open(log))
    print(v,n,sum(1 for _ in open(path)))
    paths += [path,sub]
json.dump({p:sha(p) for p in paths},open('graph_manifest.json','w'),indent=2)
