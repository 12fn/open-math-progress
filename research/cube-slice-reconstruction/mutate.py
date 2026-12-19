#!/usr/bin/env python3
"""Black-box certificate mutation tests. Temporary files stay in the workspace."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
pair = root / 'certificates' / 'pair.json'

def check(path):
    return subprocess.run([sys.executable, '-B', str(root/'check.py'), str(path)],
                          capture_output=True, text=True)

if check(pair).returncode != 0:
    sys.exit('valid certificate failed')

def swap(images):
    images[0], images[1] = images[1], images[0]

tests = [
    ('P vertex', lambda d: d['P2'][0].__setitem__(2, 1), 'P vertex list'),
    ('Q vertex', lambda d: d['Q2'][3].__setitem__(1, 2), 'Q vertex list'),
    ('noninjective map', lambda d: d['image'].__setitem__(0, 0), 'bijection'),
    ('wrong permutation', lambda d: swap(d['image']), 'Q edges'),
    ('fake edge', lambda d: d['edges'][4].__setitem__(1, 5), 'P edges'),
    ('wrong P facet', lambda d: d['Pfacets'].__setitem__(-1, 10), 'P facets'),
    ('extra Q facet', lambda d: d['Qfacets'].insert(3, 3), 'Q facets'),
]
with tempfile.TemporaryDirectory(dir=root) as tmp:
    bad = Path(tmp) / 'bad.json'
    for label, mutation, reason in tests:
        data = json.loads(pair.read_text())
        mutation(data)
        bad.write_text(json.dumps(data))
        r = check(bad)
        if r.returncode != 1 or r.stderr.strip() != 'REJECT: '+reason:
            sys.exit(f'mutation test failed: {label}, exit {r.returncode}, {r.stderr}')
        print(label, '->', r.stderr.strip())
