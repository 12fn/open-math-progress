"""Deliberately false goals must fail reduction."""
from pathlib import Path
import json, subprocess, tempfile
def test(f,pattern,change):
    lines=Path('lean/'+f+'.lean').read_text().splitlines()
    t=next(x for x in lines if x.startswith('theorem ') and pattern in x)
    u=t.replace(pattern,change,1)
    assert t!=u
    with tempfile.TemporaryDirectory(dir='lean') as d:
        p=Path(d)/'Bad.lean'
        p.write_text('\n'.join(lines[:4]+[u])+'\n')
        r=subprocess.run(['bash','lean/run.sh',str(p)],capture_output=True,text=True)
        z=r.stdout+r.stderr
        assert r.returncode!=0 and 'decide' in z and 'false' in z.lower(),z[:500]
        print('rejected',t.split()[1])
c=json.load(open('certificates.json'))['L10n14{1}']
B=c['basis'];V=c['V']
test('L10n14_1',str(B),str([[0]*len(V)]+B[1:]))
test('L9a20_1',' 3 0 = true',' 2 0 = true')
d=next(f for f in Path('lean/pds').glob('*.lean') if 'theorem PDL10n14_1 ' in f.read_text())
test('pds/'+d.stem,str(V)+' = true',str([[33]*len(V)]+V[1:])+' = true')
f=next(f for f in Path('lean/gaps').glob('*.lean') if 'theorem gapL11n15_0 ' in f.read_text())
test('gaps/'+f.stem,'(6656, 1, 0)','(6656, -1, 0)')
