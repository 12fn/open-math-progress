"""Negative tests on in-memory copies. Run with python mutate.py."""
from copy import deepcopy
from pathlib import Path
from check import validate, cases
import json

def reject(tag, candidate, expected, reason):
    try:
        validate(candidate,expected)
    except ValueError as err:
        if str(err)!=reason:
            raise
        print('rejected', tag, '-', err)
        return
    raise RuntimeError('accepted mutation: '+tag)

for name,units in cases.items():
    good = json.loads(Path('cert',name+'.json').read_text())
    print(validate(good,units))
    d = deepcopy(good)
    d['history'][1] = d['history'][0]
    reject('repeat placement',d,units,'bad history')
    d = deepcopy(good)
    for row in d['strategy']:
        if row[3] is not None:
            row[3]=None
            break
    reject('reverse a comparison',d,units,'unanswered challenge')
    d = deepcopy(good)
    d['strategy'].pop()
    reject('drop root',d,units,'missing root inequality')
    d = deepcopy(good)
    d['sixteenths'] = units-2
    reject('wrong numerator, even if the requested value changes too',d,units-2,
           'missing root inequality')
    # Change the very first witness in the DAG to an unavailable action.
    d = deepcopy(good)
    next(r for r in d['strategy'] if r[3] is not None)[3]=999
    reject('false reply',d,units,'invalid refutation')

import graph_check as graph
for name,units in (('unit',1),('chain',7)):
    bad = graph.load(name)
    bad['components'][0]-=1
    bad['components'][-1]+=1 if len(bad['components'])>1 else 0
    try:
        graph.verify(bad,units)
    except ValueError as err:
        if str(err)!='false component value':
            raise
        print('rejected altered component value for',name)
    else:
        raise RuntimeError('graph checker accepted mutation')
