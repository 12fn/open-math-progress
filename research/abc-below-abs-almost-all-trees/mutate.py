"""Replay the standalone checker on good and corrupted copies, with expected failure sites."""
from copy import deepcopy
import json,subprocess,sys,tempfile
from pathlib import Path
def run(path):
    return subprocess.run([sys.executable,'verify.py',str(path)],capture_output=True,text=True)
source=Path('boxes.json')
r=run(source)
if r.returncode:sys.exit(r.stderr)
print(r.stdout,end='')
data=json.loads(source.read_text())
with tempfile.TemporaryDirectory(dir='.') as d:
    p=Path(d)/'broken.json'
    for name,k,field,i,bad,reason in [
        ('radius too large','UA','x',1,'0.339','radius'),
        ('wrong critical height','U4','y',0,'1.119','height'),
        ('lower bound too high','LA','mu',0,'-0.019','mean bound 1'),
        ('upper bound too low','L4','mu',1,'-0.021','mean bound -1')]:
        b=deepcopy(data[k])
        if field=='x':b[field]=[bad,'0.34']
        if field=='y':b[field]=[bad,'1.12']
        if field=='mu':b[field]=[bad,'-0.018'] if i==0 else ['-0.022',bad]
        p.write_text(json.dumps({k:b,**{t:v for t,v in data.items() if t!=k}}))
        r=run(p)
        if r.returncode==0 or 'ValueError: '+reason not in r.stderr:sys.exit('unexpected result '+r.stderr)
        print('rejected',name,'in',k)

with tempfile.TemporaryDirectory(dir='.') as d:
    p=Path(d)/'wrong.json'
    ref=json.loads(Path('threshold.json').read_text())
    for k,v,why in [('terminalCharge','0.20','charge'),('positiveGain','0.00005','gain'),
                    ('LA',['0.36787','0.36789','1.0001','1.1'],'incident score')]:
        p.write_text(json.dumps({**ref,k:v}))
        r=subprocess.run([sys.executable,'threshold.py',str(p)],capture_output=True,text=True)
        if r.returncode==0 or 'ValueError: '+why not in r.stderr:sys.exit('unexpected result '+r.stderr)
        print('rejected threshold mutation',k)

with tempfile.TemporaryDirectory(dir='.') as d:
    p=Path(d)/'wrong.json'
    ref=json.loads(Path('patterns.json').read_text())
    for k,v,why in [('linkImprovementLower','0.015','link'),('endIncrementLower','0.000058','end step')]:
        p.write_text(json.dumps({**ref,k:v}))
        r=subprocess.run([sys.executable,'patterns.py',str(p)],capture_output=True,text=True)
        if r.returncode==0 or 'ValueError: '+why not in r.stderr:sys.exit('unexpected result '+r.stderr)
        print('rejected pattern mutation',k)

# Corrupt the embedded chemical charge bounds while keeping the same verifier.
import verify
try:
    verify.extra({(3,1):(15130,15132)})
except ValueError as err:
    if str(err)!='charge (3, 1)':raise
    print('rejected false chemical charge bracket')
else:sys.exit('accepted bad charge bracket')
