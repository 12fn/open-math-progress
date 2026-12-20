"""Test rejection on altered inputs in a fresh relative subdirectory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json
import sys

def run_check(p,msg):
    proc=run([sys.executable,'verify.py',str(p)],capture_output=True,text=True)
    if not (proc.returncode==1 and proc.stderr.strip().endswith("ValueError: "+msg)):
        raise RuntimeError("mutation survived or unrelated error: "+proc.stderr)
    print("Rejected",msg)

with TemporaryDirectory(dir='.') as tmp:
    p=Path(tmp).relative_to(Path.cwd()) if Path(tmp).is_absolute() else Path(tmp)
    names=['cuts','heptagon','products','leaves','prism']
    raw={name:Path(name+'.json').read_text() for name in names}
    for name in names:(p/(name+'.json')).write_text(raw[name])
    def trial(name,func,msg):
        obj=json.loads(raw[name])
        func(obj)
        path=p/(name+'.json')
        path.write_text(json.dumps(obj))
        run_check(p,msg)
        path.write_text(raw[name])
    trial('heptagon',lambda h:h[0].__setitem__(1,'ZIIXZII'),'not a Pauli eigenstate')
    trial('cuts',lambda c:c['42']['groups']['X'].__setitem__(1,c['42']['groups']['X'][0]),'compatible pair')
    trial('cuts',lambda c:c['40'].__setitem__('lower',12),'wrong lower bound')
    trial('products',lambda u:u['44'][0][0][0].__setitem__(0,17),'product sum is not proportional')
    trial('cuts',lambda c:c['288'].__setitem__('lower',24),'wrong lower bound')
    trial('cuts',lambda c:c.pop('487'),'missing or extra ID')
    trial('leaves',lambda c:c['39'].__setitem__(0,3),'not the claimed leaf')
    trial('prism',lambda c:c['533'].__setitem__(0,5),'invalid permutation')
