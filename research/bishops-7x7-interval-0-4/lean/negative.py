"""Check that the kernel refuses corrupted witness and truth-table assertions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

for name,claim in [
    ('move a bishop', '∀ i : Fin 5, freq b grid i.val = 6'),
    ('flip one truth-table bit', '(runChecks 0 23 0 ^^^ 1) = full 23'),
]:
    with TemporaryDirectory(dir='.') as d:
        path = Path(d) / 'Negative.lean'
        path.write_text('''import Bishop
open Bishop
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
def b : Board := fun i => if i < 2 then exampleBoard (1-i) else exampleBoard i
example : ''' + claim + ' := by decide +kernel\n')
        p = subprocess.run(['./run',str(path)], text=True, capture_output=True)
        msg = p.stdout + p.stderr
        if p.returncode != 1 or "Tactic `decide` proved that the proposition" not in msg or "is false" not in msg:
            raise RuntimeError((name,p.returncode,msg[:600]))
        print('Lean rejected:', name)
