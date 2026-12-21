"""Exercise the same standalone checker against altered in-memory certificates."""
import json
from copy import deepcopy
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from check import check
with open('certificates.json') as f:
    data=json.load(f)
check(data)
def test(n,field,key=None,index=0,negative=False):
    changed=deepcopy(data)
    seq=changed[n][field]
    if key:seq=seq[key]
    old=seq[index] if field!="prime" else 1
    if field=="prime": changed[n][field]=4
    else: seq[index]=(old+1 if type(old)==int else
                '-1' if negative else str(Fraction(old)+1))
    try:
        with redirect_stdout(StringIO()): check(changed)
    except AssertionError:
        return
    raise RuntimeError((n,field,key,index,'accepted'))
for n,row in data.items():
    for field in row:
        if field!='dual':test(n,field)
    for key in row['dual']:
        test(n,'dual',key)
        if key!='square':test(n,'dual',key,negative=True)
    print(n, 'all mutations rejected')
