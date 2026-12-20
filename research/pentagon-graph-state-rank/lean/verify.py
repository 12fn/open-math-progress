"""Compile from source in a fresh local directory with the requested Mathlib."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--mutate', action='store_true', help='also try three false finite witnesses')
args = parser.parse_args()
fc = Path(os.environ['FC'])
version = (fc / 'lean-toolchain').read_text().strip()
if version != "leanprover/lean4:v4.33.1":
    raise SystemExit(f"Unexpected toolchain {version}")
deps = sorted((fc / '.lake/packages').glob('*/.lake/build/lib/lean'))
with TemporaryDirectory(dir='.') as work:
    out = Path(work).relative_to(Path.cwd()) if Path(work).is_absolute() else Path(work)
    env = dict(os.environ, ELAN_TOOLCHAIN=version,
               LEAN_PATH=os.pathsep.join(map(str, [out, *deps])))
    subprocess.run(['lean', '--version'], env=env, check=True)
    for mod in ('Base', 'Rows', 'Masks', 'Count', 'Pentagon'):
        print('Checking', mod, flush=True)
        proc = subprocess.run(['lean', '-j', '3', '-DwarningAsError=true',
                               '-o', str(out / (mod + '.olean')), mod + '.lean'],
                              env=env, stdout=subprocess.PIPE, text=True)
        print(proc.stdout, end='', flush=True)
        proc.check_returncode()
    report = "'Pentagon.rank_R5' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if proc.stdout.strip() != report:
        raise SystemExit('Unexpected axiom report')
    print("PASS: rank_R5")

    if args.mutate:
        # Change one witness at a time, keeping proof scripts unchanged.
        tests = [('Base', '⟨2, Z false', '⟨1, Z false', 'unsolved goals'),
                 ('Rows', 'x) / 8', 'x) / 7', 'unsolved goals'),
                 ('Masks', '→ 2 ≤ weight', '→ 3 ≤ weight', 'false')]
        for mod, old, new, reason in tests:
            source = Path(mod + '.lean').read_text()
            if source.count(old) != 1:
                raise SystemExit('Mutation location changed in ' + mod)
            trial = subprocess.run(['lean', '-j', '3', '--stdin'], env=env,
                                   input=source.replace(old, new),
                                   stdout=subprocess.PIPE, text=True)
            if trial.returncode != 1 or reason not in trial.stdout:
                raise SystemExit('Unexpected mutation response for ' + mod + '\n' +
                                 trial.stdout[:700])
            print('Rejected mutation in', mod, old, '->', new)
