"""Use a temporary order-10 run to test partial logs and coverage failures."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def command(action, *extra, reject=None):
    args = [sys.executable, '-u', 'plan.py', action, '10', str(d), '--full', *extra]
    if reject is None:
        subprocess.run(args, check=True)
    else:
        result = subprocess.run(args, capture_output=True, text=True)
        if result.returncode == 0 or reject not in result.stderr:
            raise RuntimeError((reject, result.stdout, result.stderr))
        print('PASS expected rejection', reject, flush=True)


with tempfile.TemporaryDirectory(dir='tmp') as work:
    d = Path(work)
    command('run', '--limit', '13')
    log = d/'finished.jsonl'
    lines = log.read_bytes().splitlines(keepends=True)
    if len(lines) != 13:
        raise RuntimeError('wrong partial length')
    command('check', reject='missing cases')
    log.write_bytes(b''.join(lines)+lines[0])
    command('check', reject='extra or duplicate case')
    altered = json.loads(lines[-1])
    altered['pairs'] += 1
    log.write_bytes(b''.join(lines[:-1])+json.dumps(altered).encode()+b'\n')
    command('check', reject='case count')
    log.write_bytes(b''.join(lines)+b'{"id":13')
    command('check', reject='incomplete final log line')
    command('run')
    if not log.read_bytes().startswith(b''.join(lines)):
        raise RuntimeError('changed earlier records')
    command('check')
