"""Damaged copies of the certificate must be rejected by check.py."""
import json
from pathlib import Path
from copy import deepcopy
from check import verify

rows = json.loads(Path(__file__).with_name('certificate.json').read_text())
verify(rows)
def reject(name,change,reason):
    data = deepcopy(rows)
    change(data)
    try:
        verify(data)
    except ValueError as e:
        if str(e)!=reason:
            raise
        print("Rejected",name,"by",reason)
        return
    raise RuntimeError("Accepted "+name)

reject("missing regular pair",lambda a:a.pop(3),"coverage")
reject("duplicate",lambda a:a.__setitem__(2,a[1]),"unexpected or duplicate pair")
reject("invalid threshold",lambda a:a[1].update(t=8),"candidate")
reject("gain",lambda a:a[10].update(g=a[10]['g']+1),"off equation")
reject("jump target bias",lambda a:a[-1]['off'].__setitem__(13,0),"cheaper action")
reject("stationary mass",lambda a:a[15]['weights'].__setitem__(3,0),"balance")
reject("zero weights",lambda a:a[-1].update(weights=[0]*27),"empty measure")
