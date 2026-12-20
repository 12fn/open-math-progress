"""Remove a placement and check that Lean rejects the construction."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

src = Path('lean/Panel.lean').read_text().split('def transpose')[0]
i = src.index('[⟨',src.index('def witness'))
j = src.index('\n',i)
src = src[:i+1] + src[j:]
with TemporaryDirectory(dir='.') as d:
    path = Path(d)/'Bad.lean'
    path.write_text(src + '\nend Panel\n')
    r = run(['lean/run','-s','65536',path],capture_output=True,text=True)
    log = r.stderr + r.stdout
    if not r.returncode or 'decide' not in log or 'reorder (covered witness)' not in log:
        raise RuntimeError(log[:1500])
    print("Lean rejected the damaged exact-cover certificate")
