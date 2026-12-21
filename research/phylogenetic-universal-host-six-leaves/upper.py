"""Check the 19-leaf certificate by enumeration of six rows of counts.

Use only at the two levels below the host vertex, ignoring the structures
inside those six groups. No directed-subtree states or symmetry reduction.
"""
from itertools import permutations, product
import sys

P = list(permutations(range(3)))

def read_host(path):
    with open(path, encoding='ascii') as f:
        chars = iter(f.read().strip())
    def want(c):
        if next(chars,None) != c:
            raise ValueError('malformed host')
    def branch():
        c = next(chars,None)
        if c == 'x':
            return 1
        if c != '(':
            raise ValueError('bad leaf or missing subtree')
        n = branch() + branch()
        want(')')
        return n
    want('(')
    groups = []
    for _ in range(3):
        want('(')
        groups.extend([branch(),branch()])
        want(')')
    want(')')
    if next(chars,None) is not None or sum(groups) != 19:
        raise ValueError('wrong order or trailing data')
    return groups

def splits(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]

def forced(x,y):
    return x>=2 and y>=2 and x+y>=5

def works(m,r):
    # m has six daughter rows. r has the three branches of the host.
    if any(r[0][a]>=2 and r[1][b]>=2 and r[2][c]>=2 for a,b,c in P):
        return True
    for i in range(3):
        x,y = m[2*i:2*i+2]
        j,k = (i+1)%3,(i+2)%3
        for a in range(3):
            # Cut at row i and column a. Match the other two rows to a.
            if not forced(r[j][a],r[k][a]):
                continue
            b,c = (a+1)%3,(a+2)%3
            if forced(x[b]+x[c], y[b]+y[c]):
                return True
            if ((x[b]>=2 and y[c]) or (y[b]>=2 and x[c]) or
                (x[c]>=2 and y[b]) or (y[c]>=2 and x[b])):
                return True
    return False

def check(path):
    groups = read_host(path)
    cases = 0
    for m in product(*map(splits,groups)):
        if not all(1<=sum(column)<=9 for column in zip(*m)):
            continue
        r = [tuple(map(sum,zip(m[i],m[i+1]))) for i in (0,2,4)]
        if not works(m,r):
            raise ValueError(f'uncovered count matrix {m}')
        cases += 1
    if cases == 0:
        raise ValueError('empty enumeration')
    print('OK n=19, all centroid count matrices covered')

if __name__ == '__main__':
    check(sys.argv[1])
