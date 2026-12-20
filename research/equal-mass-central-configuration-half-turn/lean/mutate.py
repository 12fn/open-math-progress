"""Reject a structurally valid Lean witness with a wrong first inverse entry."""
from pathlib import Path
import json
import subprocess
import tempfile

z=json.loads(Path('../witness.json').read_text())['inverse'][0][0]
source=Path('Data.lean').read_text()
if str(z) not in source:
    raise ValueError('missing target')
with tempfile.TemporaryDirectory(dir='.') as tmp:
    path=Path(tmp)/'Bad.lean'
    path.write_text(source.replace(str(z),str(z)+ '0',1))
    result=subprocess.run(['./run',str(path)],text=True,capture_output=True)
    msg=result.stdout+result.stderr
    if result.returncode==0 or 'decide' not in msg or 'defect S bInt' not in msg or 'is false' not in msg:
        raise RuntimeError('unexpected mutation result: '+msg[:1500])
    print('Lean kernel rejected corrupted inverse.')
