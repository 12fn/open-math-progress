"""Acceptance and negative tests, no search code. Run from the project root."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys

def reject(cmd, why):
    p = subprocess.run(cmd,capture_output=True,text=True)
    if p.returncode == 0 or why not in p.stderr+p.stdout:
        raise RuntimeError(f'unexpected result for {cmd}: {p.stdout} {p.stderr}')
    print('rejected:', why)

def main():
    rows=Path('pairs18.txt').read_text().splitlines()
    host,opp=rows[0].split()
    labels=iter('abcdefghijklmnopqr')
    same=''.join(next(labels) if c=='x' else c for c in host)
    with TemporaryDirectory(dir='.') as d:
        path=Path(d)/'mutated.txt'
        for lines,msg in [
            ([host+' '+same]+rows[1:],'agreement on'),
            ([rows[0]]+rows[:-1],'duplicate shape'),
            ([host+' '+opp.replace('r','q')]+rows[1:],'bad or repeated label'),
            (rows[:-1],'incomplete mass')]:
            path.write_text('\n'.join(lines)+'\n')
            reject([sys.executable,'check.py','18',path],msg)
        # Still 19 leaves, but one host daughter has only one.
        path.write_text(Path('host19.txt').read_text().replace('((x(xx))(x(xx)))','(x((xx)(x(xx))))',1))
        reject([sys.executable,'upper.py',path],'uncovered count matrix')
        if '--classify' in sys.argv:
            # Feed a falsely starred order-19 shape straight to the positive
            # proof checker, bypassing the count and the negative checks.
            word=Path('class19.txt').read_text().split()[0]
            p=subprocess.run(['./positive'],input=word+'\n',capture_output=True,text=True)
            if not p.returncode or 'unexcluded centroid' not in p.stderr:
                raise RuntimeError(p.stdout+p.stderr)
            print('rejected false positive at n=19')
        if '--lean' in sys.argv:
            # Replace the first opponent by an exact copy of its host.
            # Reuse the same kernel predicate, in a fresh input module.
            f=Path(d)/'Corrupt.lean'
            h=Path('lean/Cert000.lean').read_text().split('def part0 := [\n')[1].split(',\n')[0]
            f.write_text('import Verify\nopen Six Six.Tree\nset_option maxHeartbeats 0\n'
                         f'example : good {h} {h} = false := by decide +kernel\n')
            p=subprocess.run(['./do','--root=..',str(Path('..')/f)],cwd='lean',capture_output=True,text=True)
            if p.returncode:
                raise RuntimeError(p.stdout+p.stderr)
            print('kernel rejected identical host and opponent')

if __name__=='__main__':
    main()
