from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import os
os.chdir(Path(__file__).parent)
with TemporaryDirectory(dir='.') as d:
    p=Path(d)/'Corrupt.lean'
    p.write_text(Path('Main.lean').read_text().replace('3383200, 3383200','3383200, 3383201'))
    res=subprocess.run(['bash','check.sh',str(p.with_suffix(''))],text=True,capture_output=True)
    if res.returncode==0 or 'decide' not in res.stdout or 'false' not in res.stdout:
        raise SystemExit('unexpected result '+res.stdout+res.stderr)
    print('Kernel rejected inflated degree-two row')
