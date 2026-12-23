"""Runs the referee's programs in audit-opus/code and asserts their numbers.  sym.py and row5.py need sympy, the others nothing.

usage: run_referee.py exact        ref_exact.py: all models with 1 to 3 compartments, rational arithmetic at random integer points
       run_referee.py exact-full   the same and random models with 4, 5 and 6 compartments (about two minutes)
       run_referee.py symbolic     sym.py and row5.py: the counterexamples of CONJECTURES.md over the field of rational functions
       run_referee.py maximal      maxexact.py: 8 maximal models with 17 to 22 compartments that violate condition (*)
                                    (about five minutes)
       run_referee.py cross        cross.py: 6 models with 17 to 26 compartments that violate condition (*) and are not maximal
"""
import os
import re
import subprocess
import sys

CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'audit-opus', 'code')


def run(*args):
    r = subprocess.run([sys.executable, '-B', *args], cwd=CODE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert r.returncode == 0, r.stdout
    return r.stdout


def exact(runs, expected):
    total = {}
    for a in runs:
        out = run('ref_exact.py', *a.split())
        assert 'FAIL' not in out and 'BAD' not in out, out
        for key, v in re.findall(r"^ +(.*\S) (\d+)$", out, re.M):
            total[key] = total.get(key, 0) + int(v)
        print('  done:', a, flush=True)
    get = lambda k: total.get(k, 0)
    several = get("('T3 with missed sinks', 2)") + get("('T3 with missed sinks', 3)")
    got = [get("('T1', 'ok')"), get("('T2', 'ok')"), get("('L3', 'ok')"), get("('T3', 'ok')"), several, get("('SRC naive T1', False)")]
    print('  Theorem 1, Theorem 2, Lemma 3:', *got[:3], ' Theorem 3 (maximal):', got[3], ' two or more missed sinks among them:', got[4])
    print("  Theorem 1 wrong for the paper's map without the convention:", got[5])
    assert got == expected, got


if len(sys.argv) != 2 or sys.argv[1] not in ('exact', 'exact-full', 'symbolic', 'maximal', 'cross'):
    sys.exit(__doc__)
mode = sys.argv[1]
if mode == 'exact':
    exact(['2 all 1', '3 all 1'], [4348, 4348, 4348, 2796, 86, 56])
elif mode == 'exact-full':
    exact(['2 all 1', '3 all 1', '4 1200 2', '5 500 3', '6 100 4'], [10126, 10126, 10126, 4686, 151, 141])
elif mode == 'symbolic':
    out = run('sym.py') + run('row5.py')
    print(out, end='')
    for line in ('row1 d({0}) = 2  d(V) = 4 ', 'row2 d () = 4 ', 'row2 d (2,) = 6 ', 'row3 at no-leak point = 5 ', 'row5 d({2}) = 3 d(V) = 4 ',
                 'row6 d({1}) = 2 d(V) = 3 ',
                 '{(2,): [15, 15, 15], (2, 4): [16, 16, 16], (2, 5): [15, 15, 15], (2, 4, 5): [17, 17, 17], (0, 1, 2, 3, 4, 5): [17, 17, 17]}',
                 'rank J = 4  d=(1,1,1): rank gained 2 of 2 ', ': rank gained 1 of 2\n'):
        assert line in out, line
elif mode == 'cross':
    full, cases = None, 0
    for line in run('cross.py').splitlines():
        m = re.search(r'd\(V\)= (\d+) maximal False', line)
        if m:
            full = m.group(1)
            continue
        assert re.search(r'rank dc at Lambda_L = (\d+) ', line).group(1) == full, line
        d, bound = map(int, re.search(r'd\(L\)= (\d+) \|E\|\+nu= (\d+)', line).groups())
        assert d <= min(int(full), bound), line
        cases += 1
    print('  rank of dc at a random point with leak set L equals d(V) in all', cases, 'cases')
    assert cases == 30
else:
    out = run('maxexact.py')
    print(out, end='')
    assert out.count('maximal True') == out.count('failures []') == 8 and out.endswith('total 384\n')
print("OK: referee's programs,", mode)
