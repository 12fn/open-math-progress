"""Black-box test of check.py. No imports from generator or checker."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json, subprocess, sys

def run(path,expected):
    p=subprocess.run([sys.executable,'check.py',str(path)],capture_output=True,text=True)
    if expected is None:
        if p.returncode or 'PASS:' not in p.stdout: raise RuntimeError(p.stderr)
    elif p.returncode==0 or 'ValueError: '+expected not in p.stderr:
        raise RuntimeError(('unexpected checker response',p.stderr))
    print('OK',expected or 'valid certificate')

src=Path('certificate.json')
run(src,None)
with TemporaryDirectory(dir='.') as folder:
    path=Path(folder)/'test.json'
    for mode,why in [('c','limit cut'),('limit','limit value'),
                     ('spacing','Bellman residual'),('iid','Bellman signs'),
                     ('spacing value','wrong rounded probability'),
                     ('shortcut','wrong rounded probability'),
                     ('iid value','wrong rounded probability')]:
        d=json.loads(src.read_text())
        if mode.endswith('value'):
            d[mode.split()[0]]['values'][5]+=1
        elif mode=='shortcut':
            d['spacing']['values'][5]=866117775395446
        elif mode=='spacing':
            d[mode]['cuts'][4]+=10**15
        else:
            row=d[mode] if mode in ('c','limit') else d[mode]['cuts'][5]
            row[:]=[t+3 for t in row]
        path.write_text(json.dumps(d))
        print(mode, end=' ')
        run(path,why)
