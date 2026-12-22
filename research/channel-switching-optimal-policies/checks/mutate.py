"""Demand that the checker accepts the clean file and rejects three altered ones."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent


def run(args, why=None):
    proc = subprocess.run([sys.executable, '-B', here/'check.py', *args],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if why is None:
        if proc.returncode != 0:
            raise RuntimeError(proc.stdout)
        print(proc.stdout, end='')
    else:
        if proc.returncode == 0 or why not in proc.stdout:
            raise RuntimeError(f"Expected rejection for {why}, got {proc.stdout}")
        print("PASS: altered file rejected,", why)


run([])
with tempfile.TemporaryDirectory() as td:
    bad = Path(td)/'altered.json'
    for key, reason in [('gain', 'waiting violates bound'), ('aggressive_rate', 'switch count'),
                        ('bias', 'violates bound')]:
        rows = json.loads((here/'full.json').read_text())
        if key == 'bias':
            rows[0][key]['1,1'] = '1000'
        else:
            rows[0][key] = '-1'
        bad.write_text(json.dumps(rows))
        run([bad], reason)
