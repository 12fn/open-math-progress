"""Optional regression of the command-line output against uncompressed windows."""
from check import window, count, require
import sys, subprocess
for ell in range(1,13):
    got = subprocess.check_output([sys.executable,'sequence.py',str(ell),'260'],text=True)
    T,F = window(ell)
    expected = count(T,F,260)
    require(got==''.join(f'{i} {expected[i]}\n' for i in range(1,261)),f'ell={ell}')
    print('verified',ell,1,260)
