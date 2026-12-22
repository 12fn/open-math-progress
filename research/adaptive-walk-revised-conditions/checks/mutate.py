"""Run the standalone checker in fresh processes on a valid file and corruptions."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
def run(path):
    return subprocess.run([sys.executable,str(here/'check.py'),str(path)],
                          text=True,capture_output=True)
source = here/'certificate.json'
run(source).check_returncode()
with TemporaryDirectory(dir=here) as temp:
    bad = Path(temp)/'bad.json'
    for key in ['n','m','columns','peaks','directed','walks','density','length',
                'covariance','ranked_covariance','case count']:
        data = json.loads(source.read_text())
        row = data[1]
        if key=='case count':
            data.pop()
        elif key=='directed':
            row[key][0][0] += 1
        elif key in ['peaks','walks','columns']:
            row[key][0] += 1
        elif key in ['n','m']:
            row[key] += 1
        else:
            row[key] = '0'
        bad.write_text(json.dumps(data))
        p = run(bad)
        if p.returncode != 1 or not p.stderr.startswith('REJECT ') or 'bad '+key+'\n' not in p.stderr:
            sys.exit(f'mutation failed for {key}: {p.stdout} {p.stderr}')
        print(p.stderr.strip())
