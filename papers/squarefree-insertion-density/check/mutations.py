"""Do the checks notice errors? Damage the data or the claim and expect a non-zero exit code.

  python3 mutations.py PATH_TO_LOWER PATH_TO_UPPER

The programs are also run with python -O, which removes assert statements. They contain none, so nothing changes."""
import random
import subprocess
import sys
import tempfile
from pathlib import Path

lower, upper = sys.argv[1:3]
here = Path(__file__).resolve().parent
lines = here.joinpath('blocks.txt').read_text().split('\n')
random.seed(20261222)


def need(ok, what):
    if not ok:
        print('FAILED:', what)
        sys.exit(1)


def codes(text):
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / 'blocks.txt'
        f.write_text(text)
        runs = [[lower, f], [sys.executable, '-I', '-B', '-O', here / 'lower.py', f]]
        return [subprocess.run(r, capture_output=True).returncode for r in runs]


need(codes('\n'.join(lines)) == [0, 0], 'the undamaged data pass')
for kind in ('letter', 'mark'):
    for _ in range(20):
        new, x = list(lines), random.randrange(3)
        if kind == 'letter':
            i = random.randrange(1080)
            c = random.choice([c for c in '012' if c != new[x][i]])
            new[x] = new[x][:i] + c + new[x][i + 1:]
        else:
            marks = new[3 + x].split()
            i = random.randrange(1, 264)
            marks[i] = str(int(marks[i]) + (1 if i == 263 or random.random() < .5 else -1))
            new[3 + x] = ' '.join(marks)
        need(0 not in codes('\n'.join(new)), 'damage is noticed: ' + kind)
    print('20 of 20 changes of one %s are noticed by lower.cpp and by lower.py' % kind)
run = subprocess.run([upper, '45', '11', '40', '20'], capture_output=True, text=True)
need(run.returncode != 0 and 'no bound' in run.stdout, 'no bound with a short window')
print('with windows of 40 letters in place of 200 the upper-bound program reports that it finds no bound')
