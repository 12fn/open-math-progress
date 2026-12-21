"""Check both a good reference and syntactically valid corrupted witnesses."""
import os
from pathlib import Path
import subprocess
import tempfile
import re

here=Path(__file__).resolve().parent
os.chdir(here)
os.environ['LEAN_PATH']=str(here)
source=Path('G1_2.lean').read_text()
s,t,row=re.search(r'barrier g 14 (\d+) (\d+) (row\d+)',source).groups()
tests=[
 ('bound',f'barrier g 14 {s} {t} {row}',f'barrier g 15 {s} {t} {row}'),
 ('labels','tree g 14 0 row0','tree g 14 0 (row0 + 100)'),
 ('geometry','same (goldberg 1 2) g','same (goldberg 1 2) (compact 140 0 0 0)')]
preamble='''import G1_2
open Fullerene Fullerene.G1_2
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
for name,good,bad in tests:
    for test,ok in [(good,True),(bad,False)]:
        with tempfile.NamedTemporaryFile('w',dir=here,prefix='Check',suffix='.lean') as f:
            f.write(preamble+f'example : {test} = true := by decide +kernel\n')
            f.flush()
            ans=subprocess.run(['lean','-j1','-s65536',Path(f.name).name],text=True,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if ok and ans.returncode:
                raise SystemExit(ans.stdout)
            if not ok and (ans.returncode==0 or 'false' not in ans.stdout.lower()):
                raise SystemExit('did not get expected rejection: '+ans.stdout)
    print(name,'accepted control, rejected corruption')
