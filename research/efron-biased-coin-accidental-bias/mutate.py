"""Test the standalone verifier on a valid certificate and deliberate faults."""
from pathlib import Path
import json
from check import check, Rejected

raw = Path(__file__).with_name('certificate.json').read_bytes()
check(raw)

def corrupt(label, change, reason):
    cases = json.loads(raw)
    change(cases)
    try:
        check(json.dumps(cases))
    except Rejected as err:
        if not str(err).startswith(reason):
            raise
        print('Rejected', label, '-', err)
        return
    raise RuntimeError('accepted '+label)

def split_interval(cases):
    # Positive weights and the entire diagonal survive. Only off-diagonals change.
    row = cases[1]
    row[0][2] -= 1
    row.extend([[1,1,1],[2,2,1]])

corrupt('missing bias', lambda x: x.pop(), 'expected eleven')
corrupt('negative weight', lambda x: x[1][0].__setitem__(2,-1), 'invalid interval')
corrupt('duplicate record', lambda x: x[1].append(x[1][0]), 'invalid interval')
corrupt('single unit error', lambda x: x[1][0].__setitem__(2,x[1][0][2]+1), 'diagonal')
corrupt('diagonal-preserving split', split_interval, 'moment mismatch')
