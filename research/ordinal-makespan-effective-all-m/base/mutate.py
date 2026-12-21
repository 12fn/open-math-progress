"""Test semantic rejection on copies kept in memory."""
import json
from pathlib import Path
from copy import deepcopy
from check import check

def reject(m, data, name, reason):
    try:
        check(m,data)
    except ValueError as exc:
        if reason not in str(exc):raise
        print(m,name,"rejected",exc)
    else:
        raise RuntimeError(f"accepted {name} for m={m}")

for m in (4,5):
    orig=json.loads(Path(f'cert{m}.json').read_text())
    check(m,orig)
    bad=deepcopy(orig)
    bad['schedule']=bad['schedule'][:30]+'1'*30+bad['schedule'][60:]
    reject(m,bad,'excess picks','cap at rank')
    bad=deepcopy(orig)
    bad['instances']['start'][1][1][:2]=[2,0]
    reject(m,bad,'invalid packing','offline overload')
    bad=deepcopy(orig)
    # A smaller, still packable job size disables a necessary deduction.
    if m==4:bad['instances']['k69split'][-2][0]//=2
    else:bad['instances']['split'][-2][0]//=5
    reject(m,bad,'weakened test','no contradiction')
    bad=deepcopy(orig)
    del bad['instances']['both' if m==4 else 'last']
    reject(m,bad,'missing instance','no contradiction')
