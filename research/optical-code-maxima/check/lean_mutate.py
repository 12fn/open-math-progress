"""Run only after the successful Lean build. Require explicit false reductions."""
from pathlib import Path
import subprocess
import tempfile

for k,v in [(6,173),(7,163)]:
    # A single consecutive run fails at shift 1.
    w = list(range(k))
    dag = Path(f'lean/Dag{k}.lean').read_text().splitlines()
    # Keep only the parameter list. Remove every link from the root proof.
    root = f'def bad : Ref {k} V{k} := branch [] 0 2 [] (by decide +kernel)'
    for which,term in [('lower', f'example : verify {v} {k} [{w}] = true := by decide +kernel'),
                       ('upper', root)]:
        with tempfile.NamedTemporaryFile(mode='w', suffix='.lean', dir='lean') as tmp:
            tmp.write('import Lower\nnamespace OOC\n'+dag[3]+'\n'+term+'\nend OOC\n')
            tmp.flush()
            proc = subprocess.run(['lean/run',Path(tmp.name).name],text=True,stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            if proc.returncode != 1 or 'decide' not in proc.stdout or 'false' not in proc.stdout:
                raise RuntimeError(proc.stdout)
            print(f'Lean rejected corrupted {which} proof, weight {k}.')
