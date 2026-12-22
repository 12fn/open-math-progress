"""Ensure each cost is checked, including actions outside the displayed gaps."""
import json
import subprocess
import sys
import check

def run(obj, expected):
    r = subprocess.run([sys.executable,'check.py','/dev/stdin'],input=json.dumps(obj),
                       text=True,capture_output=True)
    if (r.returncode,r.stderr) != expected:
        raise RuntimeError((r.returncode,r.stderr))

with open('certificate.json') as f:
    d = json.load(f)
run(d,(0,''))
for row in [d]+d['skip_send']:
    for key in (list(row) if isinstance(row,dict) else range(2)):
        if key=='skip_send':
            continue
        original = row[key]
        n,den = original.split('/')
        row[key] = f'{int(n)+1}/{den}'
        run(d,(1,'REJECT: root action costs differ\n'))
        row[key] = original
print('Control accepted and all 12 one-numerator mutations rejected.')

with open('ordered.json') as f:
    table=json.load(f)
def test_ordered(code):
    r=subprocess.run([sys.executable,'bounds.py','/dev/stdin'],input=json.dumps(table),
                     text=True,capture_output=True)
    if r.returncode!=code or (code and r.stderr not in
        ('REJECT: normalization\n','REJECT: tilt\n')):
        raise RuntimeError((r.returncode,r.stderr))
test_ordered(0)
for row in table:
    for j in range(5):
        row[j]+=1
        test_ordered(1)
        row[j]-=1
print('Control accepted and all 25 one-entry mutations rejected.')

# An independent channel with its own correct certificate. The costs then agree,
# so only the test of the three signs can reject it.
rows = [check.ROWS[0]]*5
w,b,*q = check.recompute(rows)
fresh = dict(wait=str(w),probe=str(b),skip_send=[[str(x),str(y)] for x,y in zip(q[::2],q[1::2])])
try:
    check.verify(fresh,rows)
except ValueError as error:
    if not str(error).endswith('is not above the tail'):
        raise
    print('Independent channel with a fresh certificate rejected:',error)
else:
    raise RuntimeError('an independent channel was accepted')
