"""Test real files and failure messages by invoking the standalone checker."""
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
def trial(file=None, keys=(), why=None):
    with TemporaryDirectory(dir=here) as d:
        for name in ('stars','chains'):
            fn = f'{name}.json'
            item = json.loads((here/'certificates'/fn).read_text())
            if name==file:
                x=item
                for k in keys[:-1]: x=x[k]
                x[keys[-1]]+=1
            (Path(d)/fn).write_text(json.dumps(item))
        p=run([sys.executable,str(here/'check.py'),d],capture_output=True,text=True)
        if why is None:
            if p.returncode!=0: raise RuntimeError(p.stderr)
        elif not (p.returncode!=0 and p.stderr.rstrip().endswith('ValueError: '+why)):
            raise RuntimeError((keys,p.stdout,p.stderr))
        print('Clean accepted' if not file else f'Rejected {file}{keys} ({why})')
if __name__=='__main__':
    trial()
    trial('stars',(4,4),'wrong index')
    trial('stars',(7,3),'matching count or support')
    trial('stars',(4,0),'unexpected/duplicate triple')
    trial('chains',('bent','edges',2,2),'edge counts')
    trial('chains',('linear','B',7,3),'inverse identity')
    trial('chains',('zigzag','D'),'inverse identity')
    trial('chains',('bent','value',2),'wrong index')
