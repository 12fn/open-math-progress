"""Negative controls in memory. No changes to the good files."""
from contextlib import redirect_stdout
from io import StringIO
from math import comb
from pathlib import Path
from check import check

for kind in ('matching', 'nested', 'extra'):
    original = Path('certs',kind+'.txt').read_text()
    check(kind, original)
    start = 0
    for size in ([2,3,4,5,6,7,10,11,12] if kind == 'extra' else [8,9]):
        count = (comb(size,size//2)+1)//2
        idx = start + min(count,5)-1
        start += count
        for attack in ['repeat', 'malformed', 'omit']:
            if count == 1 and attack == 'repeat':
                continue
            lines = original.splitlines()
            if attack == 'omit':
                lines.pop(idx)
            elif kind != 'matching':
                lines[idx] = lines[idx-1] if attack == 'repeat' else '0'*size
            else:
                case = lines[idx].split()
                case[-1] = case[-2] if attack == 'repeat' else '0'*size
                lines[idx] = ' '.join(case)
            try:
                with redirect_stdout(StringIO()):
                    check(kind, '\n'.join(lines))
            except ValueError as error:
                if attack == 'repeat' and 'rank failure' not in str(error):
                    raise
                print('rejected', kind, size, attack, str(error).split(':')[0])
            else:
                raise SystemExit(f'accepted corruption {kind} {size} {attack}')
