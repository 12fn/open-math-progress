"""Negative tests for the two vector tables, the potentials, and the census."""
from copy import deepcopy
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
from check import check_potential, require
from crosscheck import crosscheck

def rejected(fun, message):
    try:
        with redirect_stdout(io.StringIO()):
            fun()
    except ValueError as error:
        require(message in str(error), f'unexpected rejection {error}')
        return
    raise AssertionError('corruption accepted')

data=json.loads(Path('certificate.json').read_text())
d=deepcopy(data)
d['modes'][0]['binary'][0][0][1]-=1
rejected(lambda: check_potential(d),'binary table')
d=deepcopy(data)
d['modes'][1]['profiles'][-1][1]+=1
rejected(lambda: check_potential(d),'vectors not closed')
for name in ('p','q'):
    d=deepcopy(data)
    d[name][0][0]+=1
    rejected(lambda: check_potential(d),'potential fails at E')
text=Path('census.txt').read_text()
rejected(lambda: crosscheck(text.replace('1 0 2 2 1 E','1 0 1 2 1 E')),'incorrect sample')
rejected(lambda: crosscheck(text.rsplit('\n',2)[0]+'\n'),'gap two orbit count')
print('Rejected six corrupted certificates.')
