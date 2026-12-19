#!/usr/bin/env python3
"""Pass wrong, well-formed certificates to each standalone checker."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def corrupt(path, checker, edit):
    cert = json.loads(Path('certificates',path).read_text())
    edit(cert)
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        f = Path(tmp, path)
        f.write_text(json.dumps(cert))
        r = subprocess.run([sys.executable,'-B',checker,str(f)],text=True,capture_output=True)
        if r.returncode != 1 or not r.stderr.startswith('REJECT:'):
            raise RuntimeError((checker,r.returncode,r.stdout,r.stderr))
        print('PASS: mutation in',path,'was rejected by',checker,flush=True)


def change_count(data):
    data[-1][-1] += 1


def change_coefficient(data):
    data['newton'][5][2][6] -= 1


def change_schemes(data):
    data['schemes'] += 1


if __name__ == '__main__':
    corrupt('d3.json','check_schemes.py',change_coefficient)
    corrupt('d3.json','check_schemes.py',change_schemes)
    corrupt('counts.json','check_counts.py',change_count)
