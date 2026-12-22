"""Corrupt each certificate field, then require a rejection from check.py."""
from copy import deepcopy
from pathlib import Path
import json
from check import check

data=json.loads(Path(__file__).with_name('certificate.json').read_text())
check(data,False)
tests=0
for k,row in enumerate(data):
    for field,v in row.items():
        for i in range(len(v) if isinstance(v,list) else 1):
            changed=deepcopy(data)
            if isinstance(v,list):
                changed[k][field][i]+=1
            elif isinstance(v,str):
                changed[k][field]=v[:-1]+str((int(v[-1])+1)%10)
            else:
                changed[k][field]+=1
            try:
                check(changed,False)
            except ValueError:
                tests+=1
            else:
                raise RuntimeError(('accepted mutation',k+1,field,i))
print('Certificate verified. Rejected all',tests,'single-entry corruptions')
