"""Damage the certificates and the checker, and require the expected rejection."""
from pathlib import Path
import json, subprocess, sys, tempfile

def run(name, expected, change=lambda c: None, code=None):
    c = json.loads(Path('certificates/' + name + '.json').read_text())
    change(c)
    with tempfile.TemporaryDirectory() as root:
        cert, prog = Path(root) / 'mutant.json', Path(root) / 'checker.py'
        cert.write_text(json.dumps(c))
        text = Path('check_' + name + '.py').read_text()
        if code:
            if text.count(code[0]) != 1:
                raise RuntimeError('mutation does not apply: ' + code[0])
            text = text.replace(*code)
        prog.write_text(text)
        r = subprocess.run([sys.executable, '-B', str(prog), str(cert)],
                           text=True, capture_output=True)
        if r.returncode == 0 or ('ValueError: ' + expected) not in r.stderr:
            raise RuntimeError((r.returncode, r.stdout, r.stderr))
        print('Rejected as expected:', name, '-', expected)

def move_one(c):
    c['4']['1'] += 1
    c['4']['3'] -= 1

# Damaged certificates.
run('entry', 'unique price', lambda c: c['main']['after'].update(prices=['36/25', '64/25']))
run('entry', 'rows', lambda c: c['main']['before']['rows'].__setitem__(0, ['8', '13']))
run('entry', 'supply', lambda c: c['main']['before'].update(earned_on_chore_one=['1', '1/5', '11/50']))
run('entry', 'cheapest bundle', lambda c: c['main']['after'].update(earned_on_chore_one=['7/10', '1/2', '1/5', '0']))
run('entry', 'disutility', lambda c: c['main']['after']['disutility'].__setitem__(1, '4'))
run('counts', 'bad row 4', move_one)
run('counts', 'bad row 40', lambda c: c['40'].__setitem__('79', 0))
# Damaged checker: the final comparison reversed, and one side of condition (1) dropped.
run('entry', 'B worse off', code=('after > before', 'after < before'))
run('entry', 'unique price', code=('<= t <= sum(x <= t for x in th)', '<= t'))
