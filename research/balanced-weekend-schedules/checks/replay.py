"""Check example reproducibility. The independent validator never imports the generator."""
import subprocess
import sys
from pathlib import Path
from check import expected, certificate, parse, verify

for n in expected:
    if n <= 12:
        continue
    gen = Path(__file__).with_name('construct.py')
    text = subprocess.check_output([sys.executable,str(gen),str(n//2)],text=True)
    verify(parse(text), n, expected[n])
    if text != certificate(n):
        raise ValueError(f"example changed for n={n}")
    print(f"n={n} regenerated")
