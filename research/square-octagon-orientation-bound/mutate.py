"""Exercise the checker as a separate process, including one positive control."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
original = (here/'certificate.json').read_text()
with TemporaryDirectory(dir=here) as d:
    p = Path(d)/'case.json'
    for kind in ['control','port','direction','exclusion','padding','perimeter','budget','threshold']:
        c = json.loads(original)
        if kind=='port': c['faces'][1][0] = 'N01'
        if kind=='direction': c['faces'][2].reverse()
        if kind=='exclusion': c['forbidden'][1][1] -= 1
        if kind=='padding': c['pad'] = 1
        if kind=='perimeter': c['perimeter'] -= 1
        if kind=='budget': c['pair_budget'] -= 1
        if kind=='threshold': c['comparison_fourth_power'] += 1
        p.write_text(json.dumps(c))
        r = subprocess.run([sys.executable,str(here/'check.py'),str(p)],capture_output=True,text=True)
        ok = (r.returncode==0 if kind=='control' else r.returncode!=0 and 'ValueError:' in r.stderr)
        if not ok: raise SystemExit(f'unexpected {kind} result: {r}')
        print(kind, 'accepted' if not r.returncode else 'rejected')
