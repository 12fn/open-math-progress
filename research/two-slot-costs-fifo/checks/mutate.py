"""Test the verifier on structural and numerical damage. No files are overwritten."""
import contextlib,copy,io,json
from pathlib import Path
from check import verify
original=json.loads(Path('certificate.json').read_text())
with contextlib.redirect_stdout(io.StringIO()):
    verify(original)
def trial(desc,change):
    data=copy.deepcopy(original)
    change(data)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            verify(data)
    except (KeyError,ValueError) as exc:
        print('rejected',desc,exc)
        return
    raise RuntimeError('accepted '+desc)
trial('missing action',lambda d:d[0][0].__setitem__(1,-1))
trial('empty destination',lambda d:d[1][1][0].clear())
trial('wrong phase',lambda d:d[2][0].__setitem__(1,0))
for i in range(7):
    for k in [2,3]:
        def damage(d):
            row=d[i][1]
            (row[0] if i<3 or i==6 else row)[0][k]+=10000
        trial(f'table {i+1} potential {k-1}',damage)
trial('missing double outside',lambda d:d[5][1].pop())
