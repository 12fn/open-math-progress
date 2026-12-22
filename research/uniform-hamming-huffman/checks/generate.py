"""Emit explicit witnesses. The verifier has no dependency on this file."""
from itertools import product
import json
from pathlib import Path

def build(h):
    words = [''.join(w) for w in product('01', repeat=h)]
    units = [w for w in words if w.count('1') == 1]
    short = [w for w in words if w.count('1') % 2 and w not in units]
    deep = [w + pair for w in units for pair in ('00', '11')]
    return dict(h=h, two=short + deep,
                three=short + [units[0] + '0'] + deep[2:] + ['0'*h + '10'])

if __name__ == '__main__':
    for h in (7, 8, 9, 11, 13):
        Path(f'certificates/{h}.json').write_text(json.dumps(build(h), indent=1)+'\n')
