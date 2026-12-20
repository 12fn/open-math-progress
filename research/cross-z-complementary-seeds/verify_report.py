"""Check the reported parameters and every positive witness from scratch.
For exhaustiveness use check.cpp and/or the Lean proofs as described in RESULT.md.
"""
from itertools import product
from pathlib import Path
import re

def require(cond):
    if not cond:
        raise ValueError("inconsistent report or certificate")

def records(text):
    blocks = text.split('M ')
    require(blocks.pop(0) == '')
    for block in blocks:
        lines = block.splitlines()
        M = int(lines.pop(0))
        while lines and lines[0].startswith('tree '):
            lines.pop(0)
        require(lines.pop(0) == f'solutions {len(lines)}')
        require(len(lines) == len(set(lines)))
        yield M, lines

def test(M, line):
    n = M//2
    require(re.fullmatch('[+-]{%d} [+-]{%d}' % (n-1,n+1), line))
    a,b = [[1 if c=='+' else -1 for c in s] for s in line.split()]
    require(a[0] == b[0] == b[1] == 1)
    c,d = a+b,a+[-v for v in b]
    for lag in range(1-M,M):
        def corr(x,y):
            return sum(x[i]*y[i+lag] for i in range(M) if 0 <= i+lag < M)
        val = abs(corr(c,c) + corr(d,d))
        require(val == (2*M if lag==0 else 2 if abs(lag)==n else 0))
        if abs(lag)>n:
            require(corr(c,d)+corr(d,c)==0)

def golay(M):
    # 2^8 already exceeds this entire range.
    return M in {2**a*10**b*26**c for a,b,c in product(range(8),repeat=3)}

def main():
    target = list(records(Path('cert/targets.txt').read_text()))
    req = [60,66,70,72,76,84,88,92]
    require([M for M,_ in target]==req)
    require([(M//2-1) for M in req]==[29,32,34,35,37,41,43,45])
    require(all(not golay(M) and not s for M,s in target))
    spec = list(records(Path('cert/spectrum.txt').read_text()))
    require([M for M,_ in spec]==[6,*range(8,165,4)])
    pos = {6:2,8:2,12:4,16:4,20:2,24:2,28:4,48:8,56:4}
    require({M:len(s) for M,s in spec if s}==pos)
    non = [M for M in pos if not golay(M)]
    require(non == [6,12,24,28,48,56])
    for M in non:
        require(all(u*u+v*v!=M for u in range(M+1) for v in range(M+1)))
    for M,s in spec:
        for line in s:
            test(M,line)
    for M,d in [(60,13),(72,16),(76,17),(84,19),(88,20),(92,21),(100,23)]:
        src=Path(f'lean/M{M}.lean').read_text()
        basis=re.search(r'def basis\d+ : List ℕ := \[([0-9, ]+)\]',src)
        require(len(basis.group(1).split(','))==d)
    print('Report, arithmetic and direct signed-lag checks passed')

if __name__=='__main__':
    main()
