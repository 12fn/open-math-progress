"""Run the actual verifier on corrupted files. Temporary data stays in cwd."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, json, sys
def reject(folder, reason):
    run=subprocess.run([sys.executable,'check.py',str(folder)],capture_output=True,text=True)
    if run.returncode==0 or 'ValueError: '+reason not in run.stderr:
        raise RuntimeError((run.stdout,run.stderr))
    print('rejected:',reason)
with TemporaryDirectory(dir='.') as tmp:
    d=Path(tmp)
    source=Path('certificates')
    p='patches.json'
    t='levels.txt'
    raw=(source/p).read_text()
    original=(source/t).read_text()
    (d/t).write_text(original)
    rows=json.loads(raw)
    rows['first'][0][2]-=1
    (d/p).write_text(json.dumps(rows))
    reject(d,'cell count')
    rows=json.loads(raw)
    rows['extended']=rows['10981']
    (d/p).write_text(json.dumps(rows))
    reject(d,'invariants')
    (d/p).write_text(raw)
    (d/t).write_text(original.replace('7905 7905 1','7905 7905 0',1))
    reject(d,'incorrect winner at 7905')
