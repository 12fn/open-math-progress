"""Check that the statements and axiom logs match the named rows and the certificate-to-literal conversions."""
from pathlib import Path
import os, subprocess, tempfile, json, sys
root=Path.cwd()
with tempfile.TemporaryDirectory(dir=root) as t:
    tmp=Path(t)
    for k in ['certificates.json','lee.json','sources','check.py']:
        (tmp/k).symlink_to(root/k)
    (tmp/'lean').mkdir()
    for code in ['gen','batch','draw','emit_lee']:
        subprocess.run([sys.executable,'-B',root/('lean/'+code+'.py')],cwd=tmp,check=True)
    expected={}
    for f in (tmp/'lean').rglob('*.lean'):
        real=root/f.relative_to(tmp)
        assert real.read_bytes()==f.read_bytes(),real
        name={'pds':'diagrams','gaps':'gaps'}.get(f.parent.name,'replay')
        for line in f.read_text().splitlines():
            if line.startswith('theorem '):
                assert line.endswith('by decide +kernel')
                expected.setdefault(name,[]).append(line.split()[1])
    for name,n in [('replay',498),('diagrams',485),('gaps',75)]:
        assert len(set(expected[name]))==len(expected[name])==n
        lines=(root/f'lean/{name}.txt').read_text().splitlines()
        assert sorted(lines)==sorted(f"'{thm}' depends on axioms: [propext]" for thm in expected[name])
        print(name,n,'statements and reports agree')
