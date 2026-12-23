#!/usr/bin/env python3
"""Mutation tests for check_thirteen.py and check_dodecahedron.py (standard library only).
Usage: python3 checks/mutation_test_extra.py      exit code 0 if every mutant is rejected."""
import os, subprocess, sys, tempfile
D = os.path.dirname(os.path.abspath(__file__))
def run(path, *args):
    r = subprocess.run([sys.executable, path, *args], capture_output=True, text=True)
    return r.returncode
T = os.path.join(D, 'check_thirteen.py'); P = os.path.join(D, 'check_dodecahedron.py')
assert run(T) == 0 and run(P) == 0, 'an original check fails'
tests = [('thirteen, parameters ' + a, run(T, *a.split()))
         for a in ('38 64 76', '35 65 76', '35 64 77', '34 65 76', '34 64 77', '35 66 78')]
def mutate(path, old, new):
    s = open(path).read(); assert s.count(old) == 1, old
    with tempfile.TemporaryDirectory() as d:
        q = os.path.join(d, 'm.py'); open(q, 'w').write(s.replace(old, new)); return run(q)
for path, old, new in [
    (T, 'least(13, 36) > 13*12', 'least(13, 35) > 13*12'),
    (T, 'least(7, 11) > 21', 'least(7, 10) > 21'),
    (T, 'for j in range(3))', 'for j in range(5))'),
    (P, 'p = [(0, 0), (-s, s), (0, t)]', 'p = [(0, 0), (s, s), (0, t)]'),
    (P, 'p = [(0, 0), (-s, s), (0, t)]', 'p = [(0, 0), (0, t), (0, t)]'),
    (P, 'mul = lambda x, y: (x[0]*y[0]+x[1]*y[1]', 'mul = lambda x, y: (x[0]*y[0]-x[1]*y[1]'),
    (P, 'for j in range(5):', 'for j in range(6):')]:
    tests.append((f'{os.path.basename(path)}: {old} -> {new}', mutate(path, old, new)))
for n, c in tests: print('rejected' if c else 'ACCEPTED', '|', n)
bad = sum(c == 0 for _, c in tests)
print(len(tests), 'mutants,', bad, 'accepted'); sys.exit(bad > 0)
