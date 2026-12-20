"""Negative controls, including corruptions with the correct certificate shape."""
import contextlib
import io
import json
from pathlib import Path
import shutil
import tempfile
import lower
import tree


def reject(fn, expected):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            fn()
    except ValueError as exc:
        if expected in str(exc):
            return
        raise
    raise RuntimeError('accepted mutation: '+expected)


def main():
    root = Path('cert')
    with tempfile.TemporaryDirectory(dir='.') as dirname:
        d = Path(dirname)
        for f in root.glob('*.txt'):
            shutil.copyfile(f, d/f.name)
        lower.check(d)
        for v in [*range(163,168), *range(173,180)]:
            file = d/f'{v}.txt'
            orig = file.read_text()
            lines = orig.splitlines()
            A = list(map(int,lines[0].split()))
            lines[1] = ' '.join(map(str, sorted((i+1)%v for i in A)))
            file.write_text('\n'.join(lines)+'\n')
            reject(lambda:lower.check(d),f'{v}: correlation at 0, 1,')
            lines = orig.splitlines()
            lines[0] = ' '.join(map(str,range(len(A))))
            file.write_text('\n'.join(lines)+'\n')
            reject(lambda:lower.check(d),f'{v}: correlation at 0, 0,')
            file.write_text(orig)
        print('Rejected translated duplicates and consecutive runs at all 12 lengths.')
        for k,V in ((6,range(173,180)),(7,range(163,168))):
            name = f'upper{k}.json'
            tree.check(root/name,k,V)
            for kind in ['coverage','permutation','combination','small']:
                nodes = json.loads((root/name).read_text())
                if kind=='coverage':
                    nodes[-1][1][-1].pop()
                    expected = 'missing cases'
                elif kind=='permutation':
                    nodes[-1][1][-1][0][1][1] = nodes[-1][1][-1][0][1][0]
                    expected = 'relabeling'
                elif kind=='combination':
                    next(r for _,r in nodes if r[0]=='clash')[1][0][3][0] += 1
                    expected = 'linear combination'
                else:
                    next(r for _,r in nodes if r[0]=='small')[2].pop()
                    expected = 'span'
                (d/name).write_text(json.dumps(nodes))
                reject(lambda:tree.check(d/name,k,V),expected)
            print(f'weight {k}: rejected missing branch, bad permutation, wrong coefficient and incomplete span.')


if __name__ == '__main__':
    main()
