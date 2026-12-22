"""Black-box negative controls, including a change invisible to all sections."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent
with TemporaryDirectory(dir=base) as tmp:
    p = Path(tmp)/'test.json'
    for key, index, value, diagnostic in [
        ('upper', 16, 160394, 'diagonal moment'),
        ('upper', 1, 117480, 'section 1, lag 1'),
        ('upper', 15, 10**9, 'nonpositive pivot'),
        ('x', 4, 0, 'center'),
        ('upper', 3, 0.5, 'format'),
    ]:
        data = json.loads((base/'certificate.json').read_text())
        data[key][index] = value
        if diagnostic == "diagonal moment":
            data["upper"][31] -= 1
        p.write_text(json.dumps(data))
        r = subprocess.run([sys.executable, str(base/'check.py'), str(p)],
                           capture_output=True, text=True)
        if r.returncode == 0 or 'ValueError: '+diagnostic not in r.stderr:
            raise RuntimeError((key, index, r.stdout, r.stderr))
        print(f'REJECTED {key}[{index}] = {value}: {diagnostic}')
