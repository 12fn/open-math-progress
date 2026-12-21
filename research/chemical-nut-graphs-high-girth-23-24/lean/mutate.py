"""Replay just the first positive proof with a corrupted kernel vector."""
from pathlib import Path
from subprocess import run
from tempfile import NamedTemporaryFile

source = Path('lean/Results.lean').read_text()
first = source.split('  all_goals decide +kernel', 1)[0] + '  all_goals decide +kernel\n'
start = first.index('([', first.index('def x0 '))+2
end = first.index(',', start)
bad = first[:start]+'0'+first[end:]
with NamedTemporaryFile('w', dir='lean', suffix='.lean', prefix='Mutant') as f:
    f.write(bad)
    f.flush()
    attempt = run(['lean/run', f'lean/{Path(f.name).name}'], capture_output=True, text=True)
msg = attempt.stdout+attempt.stderr
print(msg[:550])
if attempt.returncode != 1 or 'decide' not in msg or 'LinearTest' not in msg:
    raise RuntimeError('unexpected Lean response to mutation')
print('Lean rejected the damaged witness.')
