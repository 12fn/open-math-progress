"""Standalone direct certificate checker. No interval or union enumeration."""
from pathlib import Path
import re
import sys

# Ranks by label, tabulated independently of the box constructor.
RANK = (11, 0, 2, 4, 13, 3, 6, 7, 1, 8, 9, 10, 5, 12, 15, 14)

def verify(path):
    if sorted(RANK) != list(range(16)):
        raise ValueError('bad ranks')
    points = [tuple(2 + 4*RANK[(i-4*j) % 16] for j in range(4)) for i in range(16)]
    lines = Path(path).read_bytes().splitlines()
    if len(lines) != 65536:
        raise ValueError('wrong number of boxes')
    for m, line in enumerate(lines):
        if not re.fullmatch(b'[0-9a-f]{16}', line):
            raise ValueError(f'bad format for mask {m}')
        raw = bytes.fromhex(line.decode('ascii'))
        box = list(zip(raw[::2], raw[1::2]))
        for a,b in box:
            if not (0 < a < 64 and 0 < b < 64 and a != b and a%2 and b%2):
                raise ValueError(f'bad cut for mask {m}')
        # Clockwise distance from the first endpoint cannot exceed arc length.
        for i, point in enumerate(points):
            inside = all((x-a) % 64 <= (b-a) % 64 for x,(a,b) in zip(point,box))
            if inside != bool((m >> i) & 1):
                raise ValueError(f'wrong trace for mask {m} at point {i}')
    print('PASS, all 65536 explicit closed boxes on 16 points')

if __name__ == '__main__':
    verify(sys.argv[1] if len(sys.argv) > 1 else 'cert/boxes.hex')
