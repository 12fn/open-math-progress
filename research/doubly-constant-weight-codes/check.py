"""Independent check of explicit binary supports. No search dependencies."""
import sys
from pathlib import Path
from itertools import combinations

ROWS = (23,27,31,35,39,45,47,53,55,57,59,61,63,65,67,165,175,191)

def check(v,s,lines):
    used = set()
    count = 0
    for count,line in enumerate(lines,1):
        a,b,i,j = map(int,line.split())
        if not (0 <= a < v and 0 <= b < v and 0 <= i < s and 0 <= j < s):
            raise ValueError(f'coordinate out of bounds on line {count}')
        if a == b or i == j:
            raise ValueError(f'wrong weight on line {count}')
        for pair in combinations(sorted((a,b,v+i,v+j)),2):
            if pair in used:
                raise ValueError(f'repeated coordinate pair {pair} on line {count}')
            used.add(pair)
    if (v,s)==(5,7):
        if count!=6: raise ValueError("wrong size at (5,7)")
    elif 4*count > s*(v-1) or 4*(count+1) <= s*(v-1):
        raise ValueError(f'wrong size {count}')
    return count

def verify(root,rows):
    total = words = 0
    for v in rows:
        n = m = 0
        for s in range(v,2*v,2):
            path = root/f'double{v}-{s}.txt'
            with path.open(encoding='ascii') as data:
                m += check(v,s,data)
            n += 1
        print(f'v={v}  {n} codes  {m} words')
        total += n
        words += m
    print(f'OK  {total} codes  {words} words')

if __name__ == '__main__':
    if len(sys.argv)==1:
        verify(Path('certs'),ROWS)
    else:
        verify(Path(sys.argv[1]), list(map(int,sys.argv[2:])) or ROWS)
