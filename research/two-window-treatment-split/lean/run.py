"""Check the Lean files, then check that altered tables are rejected.

Needs `lean` (elan) and a formal-conjectures checkout with a built Mathlib, used only for its Mathlib.
Its place is read from the variable FC, default ~/lean/formal-conjectures. We used Lean 4.33.1.
All build output goes to a temporary directory.
"""
import os
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
FC = pathlib.Path(os.environ.get('FC') or pathlib.Path.home()/'lean'/'formal-conjectures')
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
THEOREMS = {'Split.tie_of_better', 'Split.even_beats_onOff'}
ALTERED = [
    ('raised start', '(5000000,5000000)', '(5000001,5000000)'),
    ('raised state, day 1', '(1113584,3945536)', '(1113584,4025000)'),
    ('raised final state', '(4953,17730)', '(5053,18100)'),
    ('less survival', 'stay2 : Rat := 19765', 'stay2 : Rat := 18765'),
    ('larger kept share, equal schedule', 'keep2 : Rat := 249172', 'keep2 : Rat := 262172'),
]


def lean(folder, *args):
    paths = [str(folder)]+[str(p) for p in sorted(FC.glob('.lake/packages/*/.lake/build/lib/lean'))]
    env = dict(os.environ, LEAN_PATH=':'.join(paths), ELAN_TOOLCHAIN=(HERE/'lean-toolchain').read_text().strip())
    r = subprocess.run(['lean', '-j2', *args], cwd=folder, env=env, capture_output=True, text=True)
    return r.returncode, r.stdout+r.stderr


def compile_with(table):
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        (tmp/'Table.lean').write_text(table)
        (tmp/'Split.lean').write_text((HERE/'Split.lean').read_text())
        code, out = lean(tmp, '-o', 'Table.olean', 'Table.lean')
        if code:
            sys.exit('Table.lean does not compile:\n'+out)
        return lean(tmp, 'Split.lean')


def main():
    table = subprocess.run([sys.executable, '-B', str(HERE/'make_table.py')],
                           capture_output=True, text=True, check=True).stdout
    if table != (HERE/'Table.lean').read_text():
        sys.exit('Table.lean differs from the certificate')
    for name in ('Split.lean', 'Table.lean'):
        if re.search(r'\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b', (HERE/name).read_text()):
            sys.exit('forbidden word in '+name)
    code, out = compile_with(table)
    print(out.strip())
    axioms = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", out))
    if code or set(axioms) != THEOREMS or any(set(re.split(r',\s*', v))-STANDARD for v in axioms.values()):
        sys.exit('Lean check FAILED')
    for name, old, new in ALTERED:
        code, out = compile_with(table.replace(old, new, 1))
        if old not in table or not code or 'Tactic `decide` failed for proposition' not in out:
            sys.exit('NOT REJECTED: '+name)
        print('rejected:', name)
    print('lean/run.py: both theorems check, standard axioms only, 5 altered tables rejected')


if __name__ == '__main__':
    main()
