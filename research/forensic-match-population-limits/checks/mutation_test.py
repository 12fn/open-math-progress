"""Run the verifier on disk, including intentionally corrupted copies."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
source = (here/'certificate.json').read_text()
with TemporaryDirectory() as tmp:
    path = Path(tmp)/'test.json'
    for key, i, j in [(None,0,0), ('gU',8,2), ('hU',2,1), ('gM',1,0),
                      ('hM',0,2), ('gU2poly',2,None), ('g2',0,None), ('h2',1,None), ('tails','6',2)]:
        data = json.loads(source)
        if key:
            if j is None:
                data[key][i] += 1
            else:
                data[key][i][j] += 1
        path.write_text(json.dumps(data))
        run = subprocess.run([sys.executable,'-B',str(here/'check.py'),str(path)],
                             capture_output=True, text=True)
        if key is None and run.returncode==0:
            print('Original accepted')
        elif key and run.returncode and 'ValueError:' in run.stderr:
            print('Rejected',key,i,j,run.stderr.splitlines()[-1])
        else:
            raise SystemExit(f'Unexpected outcome for {key}: {run}')
    for key in [None, 'length', 'population']:
        data = json.loads((here/'comparison.json').read_text())
        if key:
            data[key][3][1] = '1'
        path.write_text(json.dumps(data))
        run = subprocess.run([sys.executable,'-B',str(here/'check_comparison.py'),str(path)],
                             capture_output=True, text=True)
        if key is None and run.returncode==0:
            print('Comparison original accepted')
        elif key and run.returncode and 'ValueError: comparison certificate' in run.stderr:
            print('Rejected',key)
        else:
            raise SystemExit(f'Unexpected outcome for {key}: {run}')
