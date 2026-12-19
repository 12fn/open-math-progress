#!/usr/bin/env python3
"""Black-box test of check.py. Each mutation starts from the original file."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
original = (root / 'certificate.txt').read_bytes()


def invoke(data, reason):
    path.write_bytes(data)
    p = subprocess.run([sys.executable, root / 'check.py', path],
                       capture_output=True, text=True)
    if reason is None:
        ok = p.returncode == 0 and p.stdout.startswith('PASS:')
    else:
        ok = p.returncode == 1 and p.stderr.startswith('REJECT: ' + reason)
    if not ok:
        sys.exit(f'unexpected result for {data!r}: {p}')


with TemporaryDirectory(dir=root) as directory:
    path = Path(directory) / 'test.txt'
    invoke(original, None)
    # Flip a single valid bit in each mask, including the terminal cell.
    for block in range(9):
        rows = original.splitlines(keepends=True)
        mask = int(rows[block], 16) ^ (1 << (block * 259 // 8))
        rows[block] = f'{mask:065x}\n'.encode()
        invoke(b''.join(rows), 'recurrence mismatch')
    # Flip one outcome in each row of both type matrices.
    for row in range(14):
        rows = original.splitlines(keepends=True)
        changed = bytearray(rows[9+row])
        col = row % 7
        changed[col] = ord('P') if changed[col] == ord('N') else ord('N')
        rows[9+row] = changed
        invoke(b''.join(rows), 'type mismatch')
    invoke(original[:-2], 'invalid certificate format')
print('PASS: original accepted, 9 mask flips, 14 outcome flips and truncation rejected')
