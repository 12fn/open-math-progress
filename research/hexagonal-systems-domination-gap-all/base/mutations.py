#!/usr/bin/env python3
"""Black-box tests. Each modified certificate must fail for the intended reason."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent

def test(program, file, transform, why):
    data=json.loads((root/file).read_text())
    transform(data)
    with TemporaryDirectory(dir=root) as d:
        path=Path(d)/file
        path.write_text(json.dumps(data))
        args = [str(path)] if file!='eight.json' else ['witness.json',str(path)]
        r=subprocess.run([sys.executable,'-B',program,*args],cwd=root,text=True,capture_output=True)
        if r.returncode!=1 or ('REJECT: '+why) not in r.stderr:
            sys.exit(f'Unexpected result for {program} {file} {why}: {r!r}')
        print('Expected rejection:',file,why)

if __name__=='__main__':
    def nonoptimal(d):
        k,s=d['gamma']
        d['gamma']=[k+1,s+[1]]
    test('check_witness.py','eight.json',nonoptimal,'smaller solution for gamma')
    test('check_witness.py','eight.json',lambda d:d['i'].__setitem__(1,d['gamma'][1]+[1]),
         'not independent')
    test('check_witness.py','witness.json',lambda d:d['corners'][2].__setitem__(0,19),'wrong corners')
    test('check_witness.py','witness.json',lambda d:d['gamma'][1].__setitem__(-1,1),
         'undominated vertex for gamma')
    test('check_small.py','small.json',lambda d:d.pop(4),'missing leaf extension')
    test('check_small.py','small.json',lambda d:d[0][2].pop(),'not dominating')
    test('check_tables.py','tables.json',lambda d:d['single_cell']['A'][0].__setitem__(0,'----1-3'),
         'matrix A')
    test('check_tables.py','tables.json',lambda d:d['moves']['D'].__setitem__(0,'B'),
         'wrong transition')
    test('check_tables.py','tables.json',lambda d:d['prices']['CC'].__setitem__(1,3),
         'potential inequality')
