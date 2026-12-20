"""Exercise the checks on temporary mutations after the positive replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def rejected(command, expected):
    p = subprocess.run(command, capture_output=True, text=True)
    if p.returncode==0 or expected not in p.stderr:
        raise ValueError(f'missing expected diagnostic {expected!r}: {p.stderr[:200]}')
    print('Expected rejection:',p.stderr.splitlines()[-1])

with TemporaryDirectory(dir='work') as tmp:
    folder = Path(tmp).resolve().relative_to(Path.cwd())
    orders = Path('cert/orders.txt').read_text()
    test = ['python3','check_lower.py',str(folder)]
    (folder/'orders.txt').write_text(orders.replace('0123456789','0123456879',1))
    rejected(test, 'cyclic triple')
    (folder/'orders.txt').write_text(orders[11:])
    rejected(test, 'number of distinct rankings')

    six = Path('base/cert/six.txt').read_text()
    (folder/'six.txt').write_text(six.replace(' 39\n',' 40\n',1))
    rejected(['work/enumerate',str(folder/'six.txt')], 'six-point certificate mismatch')

    words = Path('cert/systems.txt').read_text().splitlines()
    words.pop(0)
    words.insert(0,'0'*120)
    (folder/'systems.txt').write_text(''.join(w+'\n' for w in words))
    rejected(['python3','classify.py',str(folder)], 'wrong orbit partition')
    for name in ['orders','rules','systems']:
        (folder/f'{name}.txt').write_text(Path(f'cert/{name}.txt').read_text())
    hints = Path('cert/extensions.txt').read_text()
    test = ['work/verify',str(folder)]
    (folder/'extensions.txt').write_text(hints.replace('+0123456789','+1023456789',1))
    rejected(test,'bad rule image')
    (folder/'extensions.txt').write_text(hints.replace('-0123894','-0123456',1))
    rejected(test,'expected exactly 38 restrictions')
print('PASS mutations')
