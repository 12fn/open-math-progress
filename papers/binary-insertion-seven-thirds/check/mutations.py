"""Do the checks notice errors? Damage the data on purpose and expect both programs to stop with an error.

  python3 mutations.py PATH_TO_VERIFY

Works in a temporary directory. The Python programs run with -O, which removes assert statements. They contain none."""
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
verify = Path(sys.argv[1]).resolve()
data = ['blocks.txt', 'words_I.txt', 'words_S.txt', 'runs_I.txt', 'runs_S.txt', 'cycle_I.txt', 'cycle_S.txt', 'caps.txt']
random.seed(20261222)


def noticed(name, lines, program):
    """Does the program, and does verify, reject the data with this one file replaced?"""
    with tempfile.TemporaryDirectory() as d:
        for f in data:
            shutil.copy(here / f, d)
        Path(d, name).write_text('\n'.join(lines) + '\n')
        runs = [[sys.executable, '-I', '-B', '-O', str(here / program)], [str(verify)]]
        return [subprocess.run(r, cwd=d, capture_output=True).returncode != 0 for r in runs]


def need(ok, what):
    if not ok:
        raise SystemExit('FAILED: ' + what)


def lines(name):
    return (here / name).read_text().splitlines()


def swap(s):
    """Exchange two different neighbouring symbols, so that all counts stay the same."""
    i = random.choice([i for i in range(len(s) - 1) if s[i] != s[i + 1]])
    return s[:i] + s[i + 1] + s[i] + s[i + 2:]


need(noticed('blocks.txt', lines('blocks.txt'), 'lower.py') == [False, False], 'undamaged data, lower.py')
need(noticed('caps.txt', lines('caps.txt'), 'upper.py') == [False, False], 'undamaged data, upper.py')
print('the undamaged data pass')

count = [0, 0]
for _ in range(12):
    x = lines('blocks.txt')
    i = random.randrange(5)
    x[i] = swap(x[i])
    count = [a + b for a, b in zip(count, noticed('blocks.txt', x, 'lower.py'))]
print('two neighbouring runs of a block exchanged: %d of 12 noticed by lower.py, %d of 12 by verify.cpp' % tuple(count))
need(count == [12, 12], 'blocks')

for mode in 'IS':
    x = lines('runs_%s.txt' % mode)
    i = random.randrange(len(x))
    s, u, l, r, p = x[i].split()
    x[i] = ' '.join((s, u, l, r, str(int(p) + 1)))
    need(noticed('runs_%s.txt' % mode, x, 'upper.py') == [True, True], 'wrong period')
    x = lines('words_%s.txt' % mode)
    x[0] = '0110'
    need(noticed('words_%s.txt' % mode, x, 'upper.py') == [True, True], 'legal word listed as forbidden')
    x = lines('cycle_%s.txt' % mode)
    x[0] = x[0][:-1]
    need(noticed('cycle_%s.txt' % mode, x, 'upper.py') == [True, True], 'shortened cycle')
    print('mode %s: a wrong period, a legal word among the forbidden ones and a shortened cycle '
          'are noticed by upper.py and verify.cpp' % mode)
