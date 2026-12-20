"""Run after building check_small. No file in certificates/ is modified."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys


def rejection(check, lines, expected):
    with TemporaryDirectory(dir='.') as folder:
        bad = Path(folder) / 'mutated.txt'
        bad.write_text('\n'.join(lines) + '\n')
        result = run([*check, str(bad)], capture_output=True, text=True)
        if result.returncode != 1 or not result.stderr.startswith('REJECT: '+expected):
            raise RuntimeError((check, result))
        print('expected rejection:',result.stderr.strip())


if __name__ == '__main__':
    small = [sys.argv[1] if len(sys.argv) > 1 else './check_small']
    local = [sys.executable, 'check_rule.py']
    classes = [sys.executable, 'check_classes.py']
    for check, path in [(small,'certificates/small.txt'),(classes,'certificates/small.txt'),
                        (local,'certificates/strategy.txt')]:
        run([*check, path], check=True)
    witness = Path('certificates/small.txt').read_text().splitlines()
    # Change just one genuine P/N entry, then duplicate a whole valid row.
    flip = witness.copy()
    flip[-5] = flip[-5][:-1] + ('P' if flip[-5][-1]=='N' else 'N')
    rejection(small,flip,'wrong P/N entry')
    wrong = witness.copy()
    wrong[-1] = 'PN'
    rejection(small,wrong,'wrong extra separation')
    witness[-5] = witness[-6]
    rejection(small,witness,'repeated signature')
    rejection(classes,witness,'duplicate class')
    plan = Path('certificates/strategy.txt').read_text().splitlines()
    illegal = plan.copy()
    illegal[1] = illegal[1].replace('12,0,11','2,0,0')
    rejection(local,illegal,'illegal move')
    # Delete a necessary option. All remaining moves are legal.
    plan[5] = plan[5].replace(' 1,0,0','')
    rejection(local,plan,'uncovered')
