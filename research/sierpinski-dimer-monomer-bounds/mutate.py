"""Black-box mutation tests. Never touches the original certificate."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def test(text, expected):
    with tempfile.TemporaryDirectory(dir='.') as d:
        path = Path(d) / 'test.json'
        path.write_text(text)
        p = subprocess.run([sys.executable,'check.py',str(path)],capture_output=True,text=True)
        if expected is None:
            ok = p.returncode == 0
        else:
            ok = p.returncode == 1 and ('REJECT: '+expected) in p.stderr
        if not ok:
            sys.exit(f'unexpected outcome: {p!r}')
        print(p.stderr.strip() or 'control accepted')

src = Path('certificate.json').read_text()
test(src,None)
rows = json.loads(src)
for d,j in [(5,0),(8,4),(11,12)]:
    obj = copy.deepcopy(rows)
    obj[str(d)][j] += 1
    test(json.dumps(obj), f'bad count d={d}, j={j}')
test('{"5": [],'+src.lstrip()[1:], 'duplicate key')
del rows['10']
test(json.dumps(rows),'wrong dimensions')
