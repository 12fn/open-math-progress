"""Standalone Hamming-distance check for the auxiliary sign rows."""
from itertools import combinations
from pathlib import Path
import sys


def check(data, width, split=False):
    count = 14 if split else width
    if len(data) != count*(width+1):
        raise ValueError("size")
    rows = []
    for start in range(0, len(data), width+1):
        row = data[start:start+width]
        if data[start+width] != 10 or any(x not in (48,49) for x in row):
            raise ValueError("format")
        if split and (row[:10].count(48) != 5 or row[10:].count(48) != 7):
            raise ValueError("unbalanced segment")
        rows.append(int(row, 2))
    for x,y in combinations(rows,2):
        if (x^y).bit_count()*2 != width:
            raise ValueError("distance")


if __name__ == "__main__":
    root = Path(sys.argv[1] if len(sys.argv)>1 else 'cert')
    check((root/'split24').read_bytes(),24,True)
    for width in (16,20,24,28):
        check((root/f'H{width}').read_bytes(),width)
    print('PASS split24, H16, H20, H24, H28')
