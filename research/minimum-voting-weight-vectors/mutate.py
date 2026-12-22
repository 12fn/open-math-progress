"""Negative tests, including a sum-preserving change to a non-designated row."""
from check import check
from pathlib import Path
import json

for damage,reason in [('delete','count'),('repeat','duplicate'),('change','total'),
                      ('transfer','changed outcome'),('boolean','row')]:
    a=json.loads(Path(__file__).with_name('certificate.json').read_text())
    if damage=='delete': a.pop()
    if damage=='repeat': a[0]=a[1]
    if damage=='change': a[0][0]+=1
    if damage=='transfer': a[0][:5]=[92,161,315,320,404]
    if damage=='boolean': a[0][0]=True
    try:
        check(a)
    except ValueError as e:
        if not str(e).startswith(reason): raise
        print('Rejected',damage,e)
    else:
        raise RuntimeError('Accepted '+damage)
