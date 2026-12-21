"""Negative tests. Feed isolated edits to the real compiler via stdin."""
from pathlib import Path
import subprocess

here=Path(__file__).resolve().parent
def reject(file,old,new):
    text=(here/file).read_text()
    if text.count(old)!=1:
        raise ValueError('ambiguous mutation point')
    p=subprocess.run(['./run.sh','--stdin'],cwd=here,input=text.replace(old,new),
                     text=True,capture_output=True)
    log=p.stdout+p.stderr
    rejected=('proved that the proposition' in log and 'is false' in log) or (
        '(kernel) application type mismatch' in log and 'decide' in log and '448' in log)
    if not p.returncode or not rejected:
        raise RuntimeError(log)
    print('kernel check rejected',old,'changed to',new)

reject('Five.lean','mixed) = 813','mixed) = 814')
reject('Tables.lean','unit) 447 =','unit) 448 =')
