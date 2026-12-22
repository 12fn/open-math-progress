"""Require kernel rejection after breaking a character identity or determinant."""
import subprocess
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
base = (here/'Cases.lean').read_text().split('def s2 :')[0]+'end Arithmetic\n'
for label,src,thm in [
    ('control',base,None),
    ('bad relation',base.replace('[-2, 1, -1, -1]', '[-1, 1, -1, -1]',1),'id1'),
    ('zero matrix',base.replace('face 0 [0, 1, 3, 5, 7, 8]', '(face 0 [0, 1, 3, 5, 7, 8]).map (fun u => {u with c := 0, d := 0})',1),'det1')]:
    with tempfile.TemporaryDirectory() as tmp:
        file=Path(tmp)/'Mutation.lean'
        file.write_text(src)
        result=subprocess.run(['bash',str(here/'lean.sh'),'-M','1500',str(file)],capture_output=True,text=True)
        log=result.stdout+result.stderr
        if thm is None:
            if result.returncode: raise RuntimeError(log)
        else:
            line=next(i for i,l in enumerate(src.splitlines(),1) if l.startswith('theorem '+thm+' '))
            if not result.returncode or f':{line}:' not in log or 'decide' not in log:
                raise RuntimeError(label+log)
        print(label,'accepted' if not thm else 'rejected')
