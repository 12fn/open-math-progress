"""Negative controls for check.py. All mutations in memory."""
from copy import deepcopy
import json
from pathlib import Path
from check import verify

for name in ['comb','fork','split']:
    obj = json.loads(Path('certificates',name+'.json').read_text())
    print(verify(name,obj))
    a,b,c,d = obj['reductions'][0]
    for label,mut in [
        ('transition count',lambda r:r['columns'][0].__setitem__(0,1)),
        ('weight',lambda r:r['columns'][c].__setitem__(4,10000)),
        ('pair tail',lambda r:r['reductions'][0].__setitem__(slice(2,None),[0,0])),
        ('missing pair',lambda r:r['reductions'].pop()),
        ('missing chart',lambda r:r['charts'].pop()),
        ('dual coefficient',lambda r:r['charts'][0][2].__setitem__(4,0)),
        ('free/limited swap',lambda r:r['charts'][0].__setitem__(slice(0,2),
                                        r['charts'][0][:2][::-1])),
    ]:
        copy = deepcopy(obj)
        mut(copy)
        try:
            verify(name,copy)
        except ValueError as why:
            print('  rejected',label,'-',why)
        else:
            raise RuntimeError('accepted '+label)
