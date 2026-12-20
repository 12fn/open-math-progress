"""Negative tests for ref_lower.py: corrupt copies of cert files and confirm rejection / changed minimum."""
import shutil, subprocess, sys, tempfile, itertools
from pathlib import Path
here = Path(__file__).parent; cert = here.parent / 'cert'
def run(d):
    r = subprocess.run([sys.executable, str(here / 'ref_lower.py'), d], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
with tempfile.TemporaryDirectory(dir=here) as t:
    shutil.copy(cert / 'orders8.txt', t)
    D = (Path(t) / 'orders8.txt').read_text().split()
    # 1. add an order that breaks some triple's never-condition
    Dset = set(D)
    for p in itertools.permutations('12345678'):
        w = ''.join(p)
        if w in Dset: continue
        (Path(t) / 'orders8.txt').write_text('\n'.join(D + [w]) + '\n')
        code, out = run(t)
        if code != 0:
            print('mutation 1 (add cycle-creating order', w, '): REJECTED ->', out.strip().splitlines()[-1]); break
    # 2. delete one order: minimum must be reported < 41 for some deletion
    for i in range(len(D)):
        (Path(t) / 'orders8.txt').write_text('\n'.join(D[:i] + D[i+1:]) + '\n')
        code, out = run(t)
        if 'min_6=40' in out:
            print('mutation 2 (delete order', D[i], '): min drops ->', out.strip()); break
    # 3. duplicate a row
    (Path(t) / 'orders8.txt').write_text('\n'.join(D + [D[0]]) + '\n')
    code, out = run(t); print('mutation 3 (duplicate):', 'REJECTED' if code else 'ACCEPTED(!)')
