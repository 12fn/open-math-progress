"""Check that changing a claimed leaf value by one fails in the kernel."""
from pathlib import Path
import subprocess


def test(name):
    text = Path(name + '.lean').read_text()
    # Keep only the first theorem and its imports and options.
    source, _ = text.split(' := by decide +kernel', 1)
    head, answer = source.rsplit(' = ', 1)
    bad = head + ' = ' + str(int(answer) + 1) + ' := by decide +kernel\nend UBP\n'
    result = subprocess.run(['./env', '--stdin'], input=bad, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 1 or 'false' not in result.stdout:
        raise RuntimeError(result.stdout[:1500])
    print(f'{name} with first subtotal incremented was rejected')


for batch in ('Batch15_0', 'Batch16_5'):
    test(batch)
