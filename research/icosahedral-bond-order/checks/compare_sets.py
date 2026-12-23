"""Runs the two classification programs and checks that both list exactly the six sets of certificate.json,
up to renaming the six points.  Usage: python3 checks/compare_sets.py      needs sympy, networkx, mpmath."""
import json, os, re, subprocess, sys
from fractions import Fraction as F
from itertools import combinations, permutations
D = os.path.dirname(os.path.abspath(__file__))
def canon(edges):
    e = [tuple(x) for x in edges]
    return min(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in e)) for p in permutations(range(6)))
def number(s):                                   # 'sqrt(5)/5', '-5/7', '0' -> (rational part, coefficient of sqrt5)
    s = s.strip()
    m = re.fullmatch(r'(-?)sqrt\(5\)/5', s)
    return (F(0), F(-1 if m[1] else 1, 5)) if m else (F(s), F(0))
want = sorted((canon(c['edges']), *((F(c[x][0], c[x][2]), F(c[x][1], c[x][2])) for x in 'ab'))
              for c in json.load(open(os.path.join(D, 'certificate.json')))['sets'])
assert len(set(want)) == 6
for prog in ('classify_eigen.py', 'classify_minors.py'):
    r = subprocess.run([sys.executable, '-B', os.path.join(D, prog)], capture_output=True, text=True)
    if r.returncode: sys.exit(prog + ' failed\n' + r.stderr)
    got = []
    for a, b, e in re.findall(r'a = (.*?)  b = (.*?)  edge list (\[.*\])', r.stdout):
        got.append((canon([tuple(map(int, p)) for p in re.findall(r'\((\d), (\d)\)', e)]), number(a), number(b)))
    if sorted(got) != want: sys.exit(prog + ': the list differs from certificate.json\n' + r.stdout)
    print('ok ', prog, 'lists exactly the six sets of certificate.json')
print('CLASSIFICATION CHECK PASSED')
