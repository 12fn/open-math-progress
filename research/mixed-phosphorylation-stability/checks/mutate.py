"""Negative controls for the independent checker."""
from copy import deepcopy
import json
import os
import subprocess
import sys

HERE=os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE,'certificate.json')) as f:
    original=json.load(f)
def run(data):
    return subprocess.run([sys.executable,'-B',os.path.join(HERE,'check.py'),'-'],input=json.dumps(data),
                          capture_output=True,text=True)
run(original).check_returncode()
for section,key,i,bad,why in [
    ('kinase','P',None,'2064/450','totals'),
    ('kinase','scores',0,'0','reflection'),
    ('kinase','scaled',2,9680888,'characteristic polynomial'),
    ('kinase','H',3,34320218953759363161506160,'Hurwitz'),
    ('hopf','constant',3,'5710133479884/60000','characteristic polynomial'),
    ('hopf','slope',1,'-3','characteristic polynomial'),
    ('hopf','s',1,'0.02351982072192733479436759547941859279','bracket'),
    ('hopf','u',0,'0.072735707722952','u'),
    ('hopf','speed',0,'0.000850098','speed'),
    ('hopf','G',1,'1.027436','Re G21'),
    ('hopf','unit_l1',0,'3.289','unit l1')]:
    data=deepcopy(original)
    if i is None:
        data[section][key]=bad
    else:
        data[section][key][i]=bad
    result=run(data)
    if result.returncode==0 or not result.stderr.strip().endswith('ValueError: '+why):
        raise RuntimeError((key,result.stdout,result.stderr))
    print('Rejected',section,key,'via',why)
