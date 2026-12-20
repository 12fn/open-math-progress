"""Run the real checker on in-memory corruptions of the certificate."""
import json
from pathlib import Path
from check import check

raw = Path('checks/cells.json').read_text()
for test, reason in [('remove','missing cell'), ('duplicate','duplicate cell'),
                     ('alter','missing cell'), ('insert','spurious cell')]:
    data = json.loads(raw)
    cells = data['2']
    if test == 'remove':
        cells.pop()
    elif test == 'duplicate':
        cells.append(cells[0])
    elif test == 'alter':
        cells[0][0] = [0,1]
    else:
        cells.append([[0,1]]*6)
    try:
        check(json.dumps(data))
    except ValueError as err:
        if reason not in str(err):
            raise
        print('Rejected', test, 'because of', err)
    else:
        raise RuntimeError('Corruption accepted: '+test)
