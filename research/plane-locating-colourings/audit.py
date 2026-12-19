"""Compare the published intervals to independently computed checker output on stdin."""
import re
import sys
from pathlib import Path

def audit(log, result):
    upper=[(int(q),int(h)) for q,h in re.findall(r'^ *(\d+) +(\d+) +\d+ signatures OK$',log,re.M)]
    lower=[(int(q),int(l)) for q,l in re.findall(r'^q=(\d+) +lower=(\d+) ',log,re.M)]
    if len(upper)!=len(set(dict(upper))) or len(lower)!=len(set(dict(lower))) or len(upper)!=31 or set(dict(upper))!=set(dict(lower)):
        raise ValueError('missing or repeated order')
    rows=re.findall(r'^\| \d+ \|.*$',result,re.M)
    tab={}
    for row in rows:
        cells=[s.strip() for s in row.split('|')[1:-1]]
        for q,val in zip(cells[::2],cells[1::2]):
            if not q:continue
            if int(q) in tab:raise ValueError('duplicate order')
            tab[int(q)]=val
    expected={}
    for q,h in upper:
        l=dict(lower)[q]
        if l>h:raise ValueError('inconsistent bounds')
        expected[q]=str(l) if l==h else f'[{l}, {h}]'
    if expected!=tab:raise ValueError('interval mismatch')
    if any(dict(upper)[q]!=dict(lower)[q] for q in (2,3,4,5,7)):
        raise ValueError('missing exact value')

if __name__=='__main__':
    source=Path('README.md').read_text()
    log=sys.stdin.read()
    audit(log,source)
    try:
        audit(log,source.replace('| 7 | 7 |','| 7 | 6 |'))
    except ValueError as err:
        if str(err)!='interval mismatch':raise
    else:raise RuntimeError('mutated table accepted')
    print('All 31 intervals match. Incorrect order-7 entry rejected.')
