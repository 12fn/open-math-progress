"""Differential test only, after families.cpp has generated the independent report."""
import subprocess
from pathlib import Path
source=Path("families.in").read_text().splitlines()
actual=Path("families.out").read_text().splitlines()
assert len(source)==len(actual)==3377
for mode,command in [('0','--band'),('4','--affine'),('5','--five')]:
    rows=[(line[2:],result) for line,result in zip(source,actual) if line[0]==mode]
    result=subprocess.run(['./reference',command],input=''.join(x+'\n' for x,y in rows),
                          text=True,capture_output=True,check=True)
    assert result.stdout.splitlines()==[y for x,y in rows],command
    print(command,len(rows),'identical')
