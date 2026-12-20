#!/usr/bin/env python3
"""Run at project root after building checks/strip. Never edit the originals."""
from pathlib import Path
import subprocess
import sys

def reject(cmd, rows, reason):
    run = subprocess.run(cmd,input=''.join(rows),text=True,capture_output=True)
    if run.returncode!=1 or run.stderr.strip()!='REJECT: '+reason:
        raise SystemExit('Unexpected result: '+repr(run))
    print('PASS mutation rejected by',cmd[-1],'-',reason)

local=Path('certs/block.txt').read_text().splitlines(True)
local[0] = local[0][:5] + str(1-int(local[0][5])) + local[0][6:]
reject([sys.executable,'checks/block.py'],local,'certificate disagrees with enumeration')
rows=Path('certs/strip.txt').read_text().splitlines(True)
i=next(i for i,r in enumerate(rows) if r.startswith('abcdefghijklmn '))
bad=rows.copy()
bad[i]='abcdefghijklmn 1\n'
reject(['checks/strip'],bad,'failed comparison')
reject([sys.executable,'checks/signed.py'],bad,'failed comparison')
del rows[i]
reject(['checks/strip'],rows,'missing initial state')
