"""Run against the standalone verifier. Require a specific semantic rejection."""
from pathlib import Path
import subprocess
import tempfile

witness = Path('witness.txt').read_bytes()
with open('packing.txt', 'rb') as f:
    cert = f.read()

def reject(name, tour, rows, error):
    with tempfile.NamedTemporaryFile(dir='.') as temp:
        temp.write(tour)
        temp.flush()
        result = subprocess.run(['./check', temp.name], input=rows, capture_output=True)
        if result.returncode != 1 or result.stderr.decode().strip() != 'REJECT ' + error:
            raise RuntimeError((name, result.returncode, result.stdout, result.stderr))
        print(name, 'rejected:', error, flush=True)

reject('long edge', witness.replace(b'69', b'99', 1), cert, 'triangle')
reject('changed venue', witness.replace(b'3002540010', b'0002540010'), cert, 'bye or repeat')
reject('duplicated library entry', witness, cert[:16] + cert[:16] + cert[32:],
       'duplicate library word')
# Decrement one positive line weight by one in the unique sharp packing.
# All coordinate bounds remain feasible, but the ratio must now fail.
prefix = b'644202044404424 404 15 31 469 27153 '
if cert.count(prefix + b'11 ') != 1:
    raise RuntimeError('tight term missing')
reject('weakened dual', witness, cert.replace(prefix+b'11 ', prefix+b'10 '),
       'insufficient packing')
