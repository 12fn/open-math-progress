"""Test the public verifier interfaces on valid and invalid inputs."""
import copy
import json
from pathlib import Path
from subprocess import run, PIPE, STDOUT
import sys
from tempfile import TemporaryDirectory

def trial(command, error=None, data=None):
    result = run(command, input=data, text=True, stdout=PIPE, stderr=STDOUT)
    if error is None:
        if result.returncode or 'sorryAx' in result.stdout:
            raise RuntimeError(result.stdout[:1500])
    elif result.returncode != 1 or error not in result.stdout:
        raise RuntimeError('mutation was not rejected for '+error+'\n'+result.stdout[:1500])
    print('PASS', error or 'valid input', command[1])

with TemporaryDirectory(dir='.') as folder:
    for name,field,error in [('finite','n','ratio outside'),('roots','x','x bracket'),
                             ('roots','l','l bracket')]:
        file = name+'.json'
        checker = [sys.executable, 'check_'+name+'.py']
        trial(checker + [file])
        cert = json.loads(Path(file).read_text())
        if name == 'finite':
            cert[field] += 1
        else:
            cert[0][field] = copy.deepcopy(cert[1][field])
        mutated = Path(folder)/file
        mutated.write_text(json.dumps(cert))
        trial(checker + [str(mutated)],error)
    checker = [sys.executable,'tangent.py']
    trial(checker + ['point.json'])
    point = json.loads(Path('point.json').read_text())
    point[0] = '1.2'
    mutated = Path(folder)/'point.json'
    mutated.write_text(json.dumps(point))
    trial(checker + [str(mutated)], 'upper tangent')
if '--lean' in sys.argv:
    source = Path('lean/Prophet.lean').read_text()
    for changed in [False,True]:
        trial(['./lean/check.sh','--stdin'], 'is false' if changed else None,
              source.replace('68525','68520') if changed else source)
