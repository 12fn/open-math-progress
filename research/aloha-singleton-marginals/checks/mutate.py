"""Every scalar must matter. Also try a normalized change preserving all singleton marginals."""
from copy import deepcopy
from pathlib import Path
import json
from fractions import Fraction
from check import verify

original = json.loads(Path(__file__).with_name('certificate.json').read_text())
verify(original)

def leaves(x):
    if isinstance(x, str):
        yield ()
    else:
        for i in (x if isinstance(x, dict) else range(len(x))):
            for path in leaves(x[i]):
                yield (i,)+path

def reject(x,label):
    try:
        verify(x)
    except ValueError:
        return
    raise RuntimeError(f'accepted corruption of {label}')

paths=list(leaves(original))
for path in paths:
    c = deepcopy(original)
    parent=c
    for k in path[:-1]:
        parent=parent[k]
    parent[path[-1]]=str(Fraction(parent[path[-1]])+Fraction(1,10000))
    reject(c,path)
c=deepcopy(original)
c['laws']['shared']=c['laws']['independent']
reject(c,'joint law replacement')
print(f'Rejected all {len(paths)} scalar mutations and a singleton-preserving law replacement.')
