"""Run the kernel checker on a bad numeral without changing the stored certificate."""
from pathlib import Path
import subprocess
import tempfile

data = Path('lean/Data.lean').read_text()
pos = data.index('0b') + 2
data = data[:pos] + ('1' if data[pos] == '0' else '0') + data[pos+1:]
main = Path('lean/Main.lean').read_text().replace('import Data\n', '')
main = main.replace('open Matrix', data + '\nopen Matrix')
main = main.split('theorem eight_exist')[0] + '\nend Eight\n'
with tempfile.TemporaryDirectory(dir='lean') as temp:
    file = Path(temp) / 'Bad.lean'
    file.write_text(main)
    proc = subprocess.run(['bash', 'lean/run.sh', str(file)], text=True, capture_output=True)
    msg = proc.stdout + proc.stderr
    if (proc.returncode != 1 or 'Tactic `decide` proved that the proposition' not in msg
            or 'test certificate = true\nis false' not in msg):
        raise RuntimeError(msg)
    print('PASS: Lean rejects the one-bit mutation by evaluating the check to false')
