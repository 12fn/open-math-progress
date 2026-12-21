"""Exercise the actual independent verifier on deliberately damaged streams."""
import gzip
from pathlib import Path
import subprocess

base = Path('cert')
parts = sorted(base.glob('*.gz'))


def data():
    for part in parts:
        with gzip.open(part, 'rb') as f:
            yield from f


positive = next(s for s in data() if s.startswith(b'V') and len(s.split()) > 3)
v = positive.split()
v[4] = str(-int(v[4])).encode()  # primitive and still full, wrong equation
bad_vector = b' '.join(v) + b'\n'
v = positive.split()
v[3] = str(-int(v[3])).encode()
bad_minor = b' '.join(v) + b'\n'


def run(chunks, expected):
    with subprocess.Popen(['./check', 'cert/counts.tsv'], stdin=subprocess.PIPE,
                          stderr=subprocess.PIPE) as proc:
        with proc.stdin:
            proc.stdin.writelines(chunks)
        msg = proc.stderr.read().decode()
        if proc.wait() != 1 or not msg.rstrip().endswith(': ' + expected):
            raise RuntimeError('unexpected verifier result: ' + msg)
        print('mutation OK,', msg.splitlines()[-1], flush=True)


run([bad_vector], 'kernel')
run([bad_minor], 'principal determinant')
run([positive, positive], 'duplicate class')
# A valid certificate with just one positive record removed.
run((s for s in data() if s != positive), 'omitted class')
