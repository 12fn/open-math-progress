"""Independent band checks, including damaged rows and missing-key controls."""
import os
from pathlib import Path
import subprocess
import tempfile
import sys


def rejected(cmd, message):
    result = subprocess.run(cmd, text=True, capture_output=True)
    if result.returncode != 1 or message not in result.stderr:
        raise RuntimeError(f"failed mutation test, expected {message}")
    print('Rejected mutation', result.stderr.splitlines()[0], flush=True)


def run(first=38, last=41, workers=4):
    if (not 38 <= first <= last <= 41 and (first, last) != (42, 52)) or not 1 <= workers <= 5:
        raise ValueError('expected first, last in 38..41 or 42 52, and workers in 1..5')
    base = Path('../grind2')
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as name:
        w = Path(name)
        for output, src in [('base', base/'check_chains.cpp'), ('bands', 'bands.cpp')]:
            subprocess.run(['g++', '-O3', '-std=c++20', '-pthread', str(src), '-o', w/output],
                           check=True, env=dict(os.environ, TMPDIR=name))
        old = w/'old'
        old.write_bytes(b''.join((base/path).read_bytes()
                                 for path in ['chains.txt', 'more.txt', 'last.txt']))
        lists = w/'lists'
        with old.open('rb') as f, lists.open('wb') as g:
            subprocess.run([w/'base', '--band'], stdin=f, stdout=g, check=True)
        for i in ([42] if first == 42 else range(first, last+1)):
            supplement = Path('upper.txt' if i == 42 else f'b{i}.txt')
            data = supplement.read_text().splitlines()
            damaged = data[0].split()
            damaged[3] = str(int(damaged[3])+1)
            # The invalid second line prevents a full scan if the mutation is missed.
            (w/'bad').write_text(' '.join(damaged)+'\ninvalid\n')
            cmd = [w/'bands', old, lists]
            options = [str(i), str(last if i == 42 else i), str(workers)]
            rejected(cmd+[w/'bad']+options, 'chain collision')
            # Enumerate misses without seeing any of the new rows.
            subprocess.run(cmd+[w/'keys']+options+['--keys'], check=True)
            compare = [w/'bands', '--table']
            subprocess.run(compare+[supplement, w/'keys'], check=True)
            (w/'drop').write_text('\n'.join(data[1:])+'\n')
            rejected(compare+[w/'drop', w/'keys'], 'uncovered prime')


if __name__ == '__main__':
    run(*map(int, sys.argv[1:]))
