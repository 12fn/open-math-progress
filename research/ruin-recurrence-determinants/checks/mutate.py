"""Run each independent verifier on the original, then require rejection after corruption."""
from copy import deepcopy
from pathlib import Path
import json
import check_grid
import check_witness

root = Path(__file__).resolve().parents[1]/'certificates'
w = json.loads((root/'witness.json').read_text())
rows = [json.loads(s) for s in (root/'grid.jsonl').read_text().splitlines()]
check_witness.check(w)
check_grid.check(rows)

def reject(fn, obj, reason):
    try:
        fn(obj)
    except ValueError as exc:
        print('Rejected', reason, '-', exc)
    else:
        raise RuntimeError('accepted corruption: '+reason)

reject(check_witness.check, dict(w, D='4'), 'witness sign')
bad = deepcopy(w)
bad['matrix'][2][2] = '1'
reject(check_witness.check, bad, 'witness entry')
reject(check_witness.check, dict(w, Y=[0,1]), 'witness law')
for i in [0,81,113,168]:
    bad = deepcopy(rows[i])
    bad[2][10] = '0'
    try:
        check_grid.check(rows[:i]+[bad]+rows[i+1:])
    except ValueError as exc:
        if 'determinant mismatch' not in str(exc):
            raise
        print('Rejected', exc)
    else:
        raise RuntimeError('accepted bad determinant')
reject(check_grid.check, rows[:-1], 'grid omission')
reject(check_grid.check, rows[:1]*2, 'grid duplication')
