"""Require specific diagnostic failures from the standalone checkers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

def reject(script, path, diagnostic):
    check = subprocess.run([sys.executable, script, str(path)], capture_output=True, text=True)
    if check.returncode == 0 or "ValueError: " + diagnostic not in check.stderr:
        raise RuntimeError(f'unexpected result for {script}: {check}')
    print('rejected by', script, '-', check.stderr.splitlines()[-1])

with TemporaryDirectory(dir='.') as d:
    p = Path(d) / "bad"
    data = Path('cert/order.txt').read_text().split()
    data[0], data[1] = data[1], data[0]
    p.write_text(' '.join(data))
    reject('check_order.py', p, 'incomplete coverage')
    rows = Path('cert/boxes.hex').read_text().splitlines()
    rows[12345] = rows[12344]
    p.write_text('\n'.join(rows) + '\n')
    reject('check_boxes.py', p, 'wrong trace for mask 12345 at point 0')
    rows[0] = '0101' + rows[0][4:]
    p.write_text('\n'.join(rows) + '\n')
    reject('check_boxes.py', p, 'bad cut for mask 0')
